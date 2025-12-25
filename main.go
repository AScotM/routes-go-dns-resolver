package main

import (
	"crypto/rand"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math"
	"net"
	"os"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode"
)

// DNS Record Types
const (
	TypeA      = 1
	TypeNS     = 2
	TypeCNAME  = 5
	TypeSOA    = 6
	TypePTR    = 12
	TypeMX     = 15
	TypeTXT    = 16
	TypeAAAA   = 28
	TypeSRV    = 33
	TypeDNAME  = 39
	TypeDS     = 43
	TypeRRSIG  = 46
	TypeNSEC   = 47
	TypeDNSKEY = 48
	TypeHTTPS  = 65
	TypeANY    = 255
)

var typeNames = map[uint16]string{
	TypeA:      "A",
	TypeNS:     "NS",
	TypeCNAME:  "CNAME",
	TypeSOA:    "SOA",
	TypePTR:    "PTR",
	TypeMX:     "MX",
	TypeTXT:    "TXT",
	TypeAAAA:   "AAAA",
	TypeSRV:    "SRV",
	TypeDNAME:  "DNAME",
	TypeDS:     "DS",
	TypeRRSIG:  "RRSIG",
	TypeNSEC:   "NSEC",
	TypeDNSKEY: "DNSKEY",
	TypeHTTPS:  "HTTPS",
	TypeANY:    "ANY",
}

// DNS Record
type DNSRecord struct {
	Name       string      `json:"name"`
	Type       uint16      `json:"type"`
	TypeName   string      `json:"type_name"`
	TTL        uint32      `json:"ttl"`
	Data       interface{} `json:"data,omitempty"`
	Section    string      `json:"section"`
	Preference *uint16     `json:"preference,omitempty"`
	Rdata      []byte      `json:"rdata,omitempty"`
	CacheTime  *time.Time  `json:"cache_time,omitempty"`
}

func (r *DNSRecord) RemainingTTL() int {
	if r.CacheTime == nil {
		return int(r.TTL)
	}
	elapsed := time.Since(*r.CacheTime).Seconds()
	remaining := int(r.TTL) - int(elapsed)
	if remaining < 0 {
		return 0
	}
	return remaining
}

func (r *DNSRecord) String() string {
	ttl := r.RemainingTTL()
	typeStr := r.TypeName

	switch r.Type {
	case TypeMX:
		return fmt.Sprintf("%s\t%d\t%d\t%s", typeStr, ttl, *r.Preference, r.Data)
	case TypeSOA:
		soa := r.Data.(map[string]interface{})
		return fmt.Sprintf("%s\t%d\t%s %s (%v %v %v %v %v)",
			typeStr, ttl,
			soa["mname"], soa["rname"],
			soa["serial"], soa["refresh"], soa["retry"],
			soa["expire"], soa["minimum"])
	case TypeTXT:
		return fmt.Sprintf("%s\t%d\t\"%s\"", typeStr, ttl, r.Data)
	case TypeSRV:
		srv := r.Data.(map[string]interface{})
		return fmt.Sprintf("%s\t%d\t%v %v %v %s",
			typeStr, ttl,
			srv["priority"], srv["weight"], srv["port"], srv["target"])
	default:
		return fmt.Sprintf("%s\t%d\t%v", typeStr, ttl, r.Data)
	}
}

// DNSCache
type DNSCache struct {
	maxSize int
	cache   map[string]*cacheEntry
	mu      sync.RWMutex
	lru     []string
}

type cacheEntry struct {
	timestamp  time.Time
	records    []DNSRecord
	lastAccess time.Time
}

func NewDNSCache(maxSize int) *DNSCache {
	return &DNSCache{
		maxSize: maxSize,
		cache:   make(map[string]*cacheEntry),
		lru:     make([]string, 0, maxSize),
	}
}

func (c *DNSCache) Get(key string) []DNSRecord {
	c.mu.RLock()
	entry, exists := c.cache[key]
	c.mu.RUnlock()

	if !exists {
		return nil
	}

	now := time.Now()
	validRecords := make([]DNSRecord, 0, len(entry.records))

	for _, record := range entry.records {
		elapsed := now.Sub(entry.timestamp).Seconds()
		if int(record.TTL) > int(elapsed) {
			cachedRecord := DNSRecord{
				Name:       record.Name,
				Type:       record.Type,
				TypeName:   record.TypeName,
				TTL:        record.TTL,
				Data:       record.Data,
				Section:    record.Section,
				Preference: record.Preference,
				Rdata:      record.Rdata,
				CacheTime:  &entry.timestamp,
			}
			validRecords = append(validRecords, cachedRecord)
		}
	}

	if len(validRecords) > 0 {
		c.mu.Lock()
		entry.lastAccess = now
		c.updateLRU(key)
		c.mu.Unlock()
		return validRecords
	} else {
		c.mu.Lock()
		delete(c.cache, key)
		c.removeFromLRU(key)
		c.mu.Unlock()
		return nil
	}
}

func (c *DNSCache) Put(key string, records []DNSRecord) {
	c.mu.Lock()
	defer c.mu.Unlock()

	if _, exists := c.cache[key]; exists {
		delete(c.cache, key)
		c.removeFromLRU(key)
	}

	now := time.Now()
	c.cache[key] = &cacheEntry{
		timestamp:  now,
		records:    records,
		lastAccess: now,
	}

	c.lru = append(c.lru, key)

	if len(c.cache) > c.maxSize {
		c.evictOldest()
	}
}

func (c *DNSCache) evictOldest() {
	if len(c.lru) == 0 {
		return
	}

	oldestKey := c.lru[0]
	delete(c.cache, oldestKey)
	c.lru = c.lru[1:]
}

func (c *DNSCache) updateLRU(key string) {
	c.removeFromLRU(key)
	c.lru = append(c.lru, key)
}

func (c *DNSCache) removeFromLRU(key string) {
	for i, k := range c.lru {
		if k == key {
			c.lru = append(c.lru[:i], c.lru[i+1:]...)
			break
		}
	}
}

func (c *DNSCache) Clear() {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.cache = make(map[string]*cacheEntry)
	c.lru = make([]string, 0, c.maxSize)
}

func (c *DNSCache) Size() int {
	c.mu.RLock()
	defer c.mu.RUnlock()
	return len(c.cache)
}

// DNS Resolver
type DNSResolver struct {
	DNSServers    []string
	Timeout       time.Duration
	Retries       int
	UseTCP        bool
	RequestDNSSEC bool
	EnableCache   bool
	Cache         *DNSCache

	queryStats  map[string]int
	statsMu     sync.RWMutex
	rateLimit   map[string]time.Time
	rateLimitMu sync.Mutex
}

func NewDNSResolver(servers []string, timeout time.Duration, retries int, useTCP, requestDNSSEC, enableCache bool, maxCacheSize int) *DNSResolver {
	if len(servers) == 0 {
		servers = []string{
			"8.8.8.8:53",
			"1.1.1.1:53",
			"9.9.9.9:53",
			"208.67.222.222:53",
			"[2001:4860:4860::8888]:53",
			"[2606:4700:4700::1111]:53",
		}
	}

	return &DNSResolver{
		DNSServers:    servers,
		Timeout:       timeout,
		Retries:       retries,
		UseTCP:        useTCP,
		RequestDNSSEC: requestDNSSEC,
		EnableCache:   enableCache,
		Cache:         NewDNSCache(maxCacheSize),
		queryStats:    make(map[string]int),
		rateLimit:     make(map[string]time.Time),
	}
}

func (r *DNSResolver) isValidDomain(domain string) bool {
	if domain == "." {
		return true
	}

	domain = strings.TrimSuffix(domain, ".")

	if domain == "" || len(domain) > 253 {
		return false
	}

	labels := strings.Split(domain, ".")
	if len(labels) < 1 {
		return false
	}

	for _, label := range labels {
		// Check label length
		if len(label) < 1 || len(label) > 63 {
			return false
		}
		
		// Check first character
		if label[0] == '-' || label[len(label)-1] == '-' {
			return false
		}
		
		// Check all characters are valid
		for _, ch := range label {
			if !unicode.IsLetter(ch) && !unicode.IsDigit(ch) && ch != '-' && ch != '_' {
				return false
			}
		}
	}

	return true
}

func (r *DNSResolver) buildQuery(domain string, queryType uint16) ([]byte, uint16, int, error) {
	if domain != "." && !r.isValidDomain(domain) {
		return nil, 0, 0, fmt.Errorf("invalid domain name: %s", domain)
	}

	tid := make([]byte, 2)
	rand.Read(tid)
	transactionID := binary.BigEndian.Uint16(tid)

	flags := uint16(0x0100)
	sourcePort := 1024 + int(binary.BigEndian.Uint16(tid))%64512

	header := make([]byte, 12)
	binary.BigEndian.PutUint16(header[0:2], transactionID)
	binary.BigEndian.PutUint16(header[2:4], flags)
	binary.BigEndian.PutUint16(header[4:6], 1) // QDCOUNT
	binary.BigEndian.PutUint16(header[6:8], 0) // ANCOUNT
	binary.BigEndian.PutUint16(header[8:10], 0) // NSCOUNT
	binary.BigEndian.PutUint16(header[10:12], 1) // ARCOUNT (for EDNS)

	var qname []byte
	if domain == "." {
		qname = []byte{0}
	} else {
		labels := strings.Split(domain, ".")
		for _, label := range labels {
			qname = append(qname, byte(len(label)))
			qname = append(qname, []byte(label)...)
		}
		qname = append(qname, 0)
	}

	question := make([]byte, 4)
	binary.BigEndian.PutUint16(question[0:2], queryType)
	binary.BigEndian.PutUint16(question[2:4], 1) // CLASS IN

	edns := make([]byte, 11)
	edns[0] = 0 // root label
	binary.BigEndian.PutUint16(edns[1:3], 41) // TYPE OPT
	binary.BigEndian.PutUint16(edns[3:5], 4096) // UDP payload size

	ednsFlags := uint32(0)
	if r.RequestDNSSEC {
		ednsFlags |= 0x80000000
	}
	binary.BigEndian.PutUint32(edns[5:9], ednsFlags)
	edns[9] = 0 // RDLENGTH high byte
	edns[10] = 0 // RDLENGTH low byte

	query := append(header, qname...)
	query = append(query, question...)
	query = append(query, edns...)

	return query, transactionID, sourcePort, nil
}

func parseName(data []byte, offset int) (string, int, error) {
	var labels []string
	seenPointers := make(map[int]bool)
	maxJumps := 20
	jumpCount := 0

	for {
		if offset >= len(data) {
			return "", offset, errors.New("offset beyond packet length")
		}

		if seenPointers[offset] {
			return "", offset, errors.New("DNS compression loop detected")
		}
		seenPointers[offset] = true

		length := int(data[offset])
		if length == 0 {
			return strings.Join(labels, "."), offset + 1, nil
		}

		if (length & 0xC0) == 0xC0 {
			if offset+1 >= len(data) {
				return "", offset, errors.New("invalid DNS pointer offset")
			}

			pointer := int(binary.BigEndian.Uint16(data[offset:offset+2])) & 0x3FFF
			if pointer >= len(data) {
				return "", offset, errors.New("DNS pointer out of bounds")
			}

			jumpCount++
			if jumpCount > maxJumps {
				return "", offset, errors.New("too many DNS pointer jumps")
			}

			offset = pointer
			continue
		}

		offset++
		if offset+length > len(data) {
			return "", offset, errors.New("DNS label length exceeds packet size")
		}

		label := data[offset : offset+length]
		labels = append(labels, string(label))
		offset += length
	}
}

func parseRecordData(rtype uint16, rdata []byte, packet []byte, rdataStart int) (interface{}, error) {
	switch rtype {
	case TypeA:
		if len(rdata) != 4 {
			return hex.EncodeToString(rdata), nil
		}
		return net.IP(rdata).String(), nil

	case TypeAAAA:
		if len(rdata) != 16 {
			return hex.EncodeToString(rdata), nil
		}
		return net.IP(rdata).String(), nil

	case TypeMX:
		if len(rdata) < 3 {
			return nil, errors.New("MX record too short")
		}
		preference := binary.BigEndian.Uint16(rdata[0:2])
		exchange, _, err := parseName(packet, rdataStart+2)
		if err != nil {
			return nil, err
		}
		return map[string]interface{}{
			"exchange":   exchange,
			"preference": preference,
		}, nil

	case TypeSRV:
		if len(rdata) < 7 {
			return nil, errors.New("SRV record too short")
		}
		priority := binary.BigEndian.Uint16(rdata[0:2])
		weight := binary.BigEndian.Uint16(rdata[2:4])
		port := binary.BigEndian.Uint16(rdata[4:6])
		target, _, err := parseName(packet, rdataStart+6)
		if err != nil {
			return nil, err
		}
		return map[string]interface{}{
			"priority": priority,
			"weight":   weight,
			"port":     port,
			"target":   target,
		}, nil

	case TypeCNAME, TypeNS, TypePTR, TypeDNAME:
		target, _, err := parseName(packet, rdataStart)
		if err != nil {
			return nil, err
		}
		return target, nil

	case TypeTXT:
		var parts []string
		pos := 0
		for pos < len(rdata) {
			if pos+1 > len(rdata) {
				break
			}
			txtLen := int(rdata[pos])
			pos++
			if pos+txtLen > len(rdata) {
				break
			}
			parts = append(parts, string(rdata[pos:pos+txtLen]))
			pos += txtLen
		}
		return strings.Join(parts, ""), nil

	case TypeSOA:
		offset := rdataStart
		mname, offset, err := parseName(packet, offset)
		if err != nil {
			return nil, err
		}
		rname, offset, err := parseName(packet, offset)
		if err != nil {
			return nil, err
		}
		if offset+20 > len(packet) {
			return nil, errors.New("SOA numeric fields truncated")
		}
		serial := binary.BigEndian.Uint32(packet[offset : offset+4])
		refresh := binary.BigEndian.Uint32(packet[offset+4 : offset+8])
		retry := binary.BigEndian.Uint32(packet[offset+8 : offset+12])
		expire := binary.BigEndian.Uint32(packet[offset+12 : offset+16])
		minimum := binary.BigEndian.Uint32(packet[offset+16 : offset+20])

		return map[string]interface{}{
			"mname":   mname,
			"rname":   rname,
			"serial":  serial,
			"refresh": refresh,
			"retry":   retry,
			"expire":  expire,
			"minimum": minimum,
		}, nil

	default:
		return hex.EncodeToString(rdata), nil
	}
}

func (r *DNSResolver) parseResponse(data []byte, tid uint16) ([]DNSRecord, error) {
	if len(data) < 12 {
		return nil, errors.New("DNS response too short")
	}

	transactionID := binary.BigEndian.Uint16(data[0:2])
	flags := binary.BigEndian.Uint16(data[2:4])
	qdcount := binary.BigEndian.Uint16(data[4:6])
	ancount := binary.BigEndian.Uint16(data[6:8])
	nscount := binary.BigEndian.Uint16(data[8:10])
	arcount := binary.BigEndian.Uint16(data[10:12])

	if transactionID != tid {
		return nil, errors.New("transaction ID mismatch")
	}

	if (flags>>15)&1 != 1 {
		return nil, errors.New("not a DNS response")
	}

	totalRRs := int(qdcount) + int(ancount) + int(nscount) + int(arcount)
	if totalRRs > 1000 {
		return nil, fmt.Errorf("excessive RR count: %d", totalRRs)
	}

	rcode := flags & 0xF
	if rcode != 0 {
		errorCodes := map[uint16]string{
			0: "NOERROR", 1: "FORMERR", 2: "SERVFAIL", 3: "NXDOMAIN",
			4: "NOTIMP", 5: "REFUSED", 6: "YXDOMAIN", 7: "YXRRSET",
			8: "NXRRSET", 9: "NOTAUTH", 10: "NOTZONE",
		}
		if msg, ok := errorCodes[rcode]; ok {
			return nil, fmt.Errorf("DNS error: %s", msg)
		}
		return nil, fmt.Errorf("DNS error: RCODE_%d", rcode)
	}

	truncated := (flags>>9)&1 == 1
	if truncated && !r.UseTCP {
		fmt.Fprintf(os.Stderr, "Warning: Response truncated (TC=1), consider using TCP\n")
	}

	offset := 12

	for i := 0; i < int(qdcount); i++ {
		_, offset, err := parseName(data, offset)
		if err != nil {
			return nil, err
		}
		if offset+4 > len(data) {
			return nil, errors.New("question section truncated")
		}
		offset += 4
	}

	records := []DNSRecord{}

	sections := []struct {
		name  string
		count uint16
	}{
		{"answer", ancount},
		{"authority", nscount},
		{"additional", arcount},
	}

	for _, section := range sections {
		for i := 0; i < int(section.count); i++ {
			name, nextOffset, err := parseName(data, offset)
			if err != nil {
				return nil, err
			}
			offset = nextOffset

			if offset+10 > len(data) {
				return nil, errors.New("RR header exceeds packet size")
			}

			rtype := binary.BigEndian.Uint16(data[offset : offset+2])
			rclass := binary.BigEndian.Uint16(data[offset+2 : offset+4])
			ttl := binary.BigEndian.Uint32(data[offset+4 : offset+8])
			rdlength := binary.BigEndian.Uint16(data[offset+8 : offset+10])
			offset += 10

			if offset+int(rdlength) > len(data) {
				return nil, errors.New("RR data exceeds packet size")
			}

			rdata := data[offset : offset+int(rdlength)]
			rdataStart := offset
			offset += int(rdlength)

			if rclass != 1 {
				continue
			}

			record := DNSRecord{
				Name:     name,
				Type:     rtype,
				TypeName: typeNames[rtype],
				TTL:      ttl,
				Section:  section.name,
				Rdata:    rdata,
			}

			parsedData, err := parseRecordData(rtype, rdata, data, rdataStart)
			if err != nil {
				record.Type = TypeANY
				record.TypeName = "ANY"
				record.Data = hex.EncodeToString(rdata)
			} else {
				switch rtype {
				case TypeMX:
					if mxData, ok := parsedData.(map[string]interface{}); ok {
						pref := uint16(mxData["preference"].(uint16))
						record.Preference = &pref
						record.Data = mxData["exchange"]
					}
				case TypeSRV, TypeSOA:
					record.Data = parsedData
				default:
					record.Data = parsedData
				}
			}

			records = append(records, record)
		}
	}

	return records, nil
}

func (r *DNSResolver) sendQuery(query []byte, server string, sourcePort int) ([]byte, error) {
	r.rateLimitMu.Lock()
	lastTime, exists := r.rateLimit[server]
	if exists && time.Since(lastTime) < 100*time.Millisecond {
		time.Sleep(100*time.Millisecond - time.Since(lastTime))
	}
	r.rateLimit[server] = time.Now()
	r.rateLimitMu.Unlock()

	r.statsMu.Lock()
	r.queryStats[server]++
	r.statsMu.Unlock()

	if r.UseTCP {
		conn, err := net.DialTimeout("tcp", server, r.Timeout)
		if err != nil {
			return nil, err
		}
		defer conn.Close()
		conn.SetDeadline(time.Now().Add(r.Timeout))

		length := make([]byte, 2)
		binary.BigEndian.PutUint16(length, uint16(len(query)))

		if _, err := conn.Write(length); err != nil {
			return nil, err
		}
		if _, err := conn.Write(query); err != nil {
			return nil, err
		}

		if _, err := io.ReadFull(conn, length); err != nil {
			return nil, err
		}

		responseLength := binary.BigEndian.Uint16(length)
		response := make([]byte, responseLength)

		if _, err := io.ReadFull(conn, response); err != nil {
			return nil, err
		}

		return response, nil
	} else {
		raddr, err := net.ResolveUDPAddr("udp", server)
		if err != nil {
			return nil, err
		}

		var laddr *net.UDPAddr
		if sourcePort > 0 {
			laddr = &net.UDPAddr{IP: net.IPv4zero, Port: sourcePort}
		}

		conn, err := net.DialUDP("udp", laddr, raddr)
		if err != nil {
			return nil, err
		}
		defer conn.Close()
		conn.SetDeadline(time.Now().Add(r.Timeout))

		if _, err := conn.Write(query); err != nil {
			return nil, err
		}

		response := make([]byte, 4096)
		n, _, err := conn.ReadFromUDP(response)
		if err != nil {
			return nil, err
		}

		return response[:n], nil
	}
}

func (r *DNSResolver) getCacheKey(domain string, queryType uint16, server string) string {
	return fmt.Sprintf("%s:%d:%s", domain, queryType, server)
}

func (r *DNSResolver) Resolve(domain string, queryTypes interface{}, server string, followCnames bool, cnameDepth int) ([]DNSRecord, error) {
	if cnameDepth > 15 {
		return nil, errors.New("too many CNAME redirects (max 15)")
	}

	domain = strings.TrimSuffix(domain, ".")
	if domain != "." && !r.isValidDomain(domain) {
		return nil, fmt.Errorf("invalid domain format: %s", domain)
	}

	var types []uint16
	switch v := queryTypes.(type) {
	case string:
		if strings.Contains(v, ",") {
			typeStrs := strings.Split(v, ",")
			for _, typeStr := range typeStrs {
				qt, err := r.parseQueryType(strings.TrimSpace(typeStr))
				if err != nil {
					return nil, err
				}
				types = append(types, qt)
			}
		} else {
			qt, err := r.parseQueryType(v)
			if err != nil {
				return nil, err
			}
			types = []uint16{qt}
		}
	case uint16:
		types = []uint16{v}
	case []uint16:
		types = v
	default:
		return nil, errors.New("invalid query type")
	}

	if len(types) > 1 {
		var allRecords []DNSRecord
		for _, qt := range types {
			records, err := r.Resolve(domain, qt, server, followCnames, cnameDepth)
			if err != nil {
				fmt.Fprintf(os.Stderr, "Warning: Failed to resolve %s for %s: %v\n",
					typeNames[qt], domain, err)
				continue
			}
			allRecords = append(allRecords, records...)
		}
		return allRecords, nil
	}

	queryType := types[0]
	servers := []string{server}
	if server == "" {
		servers = r.DNSServers
	}

	cacheKey := ""
	if r.EnableCache && server != "" {
		cacheKey = r.getCacheKey(domain, queryType, server)
		if cached := r.Cache.Get(cacheKey); cached != nil {
			fmt.Fprintf(os.Stderr, "Cache hit for %s (%s)\n", domain, typeNames[queryType])
			return cached, nil
		}
	}

	var lastErrors []string

	for attempt := 0; attempt < r.Retries; attempt++ {
		for _, currentServer := range servers {
			if currentServer == "" {
				continue
			}

			startTime := time.Now()

			query, tid, sourcePort, err := r.buildQuery(domain, queryType)
			if err != nil {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: %v", currentServer, err))
				continue
			}

			response, err := r.sendQuery(query, currentServer, sourcePort)
			if err != nil {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: %v", currentServer, err))
				if attempt < r.Retries-1 {
					time.Sleep(time.Duration(math.Pow(2, float64(attempt))) * time.Second)
				}
				continue
			}

			records, err := r.parseResponse(response, tid)
			if err != nil {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: %v", currentServer, err))
				if attempt < r.Retries-1 {
					time.Sleep(time.Duration(math.Pow(2, float64(attempt))) * time.Second)
				}
				continue
			}

			if len(records) == 0 {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: no records in response", currentServer))
				continue
			}

			var finalRecords []DNSRecord
			if queryType == TypeANY {
				finalRecords = records
			} else {
				var targetRecords, cnameRecords []DNSRecord
				for _, rec := range records {
					if rec.Type == queryType && rec.Section == "answer" {
						targetRecords = append(targetRecords, rec)
					}
					if rec.Type == TypeCNAME && rec.Section == "answer" {
						cnameRecords = append(cnameRecords, rec)
					}
				}

				if len(targetRecords) > 0 {
					finalRecords = targetRecords
				} else if followCnames && len(cnameRecords) > 0 {
					cnameTarget := cnameRecords[0].Data.(string)
					fmt.Fprintf(os.Stderr, "Following CNAME %s -> %s\n", domain, cnameTarget)

					nextServer := server
					if nextServer == "" {
						nextServer = currentServer
					}

					finalRecords, err = r.Resolve(cnameTarget, queryType, nextServer, true, cnameDepth+1)
					if err != nil {
						lastErrors = append(lastErrors, fmt.Sprintf("%s: CNAME follow failed: %v", currentServer, err))
						continue
					}
				}
			}

			if len(finalRecords) > 0 {
				elapsed := time.Since(startTime).Seconds() * 1000
				fmt.Fprintf(os.Stderr, "Resolved %s (%s) via %s in %.2fms\n",
					domain, typeNames[queryType], currentServer, elapsed)

				if cacheKey != "" {
					r.Cache.Put(cacheKey, finalRecords)
				}

				return finalRecords, nil
			}
		}
	}

	return nil, fmt.Errorf("all %d attempts failed. Errors: %s", r.Retries, strings.Join(lastErrors, "; "))
}

func (r *DNSResolver) parseQueryType(queryType string) (uint16, error) {
	queryType = strings.ToUpper(queryType)
	switch queryType {
	case "A":
		return TypeA, nil
	case "NS":
		return TypeNS, nil
	case "CNAME":
		return TypeCNAME, nil
	case "SOA":
		return TypeSOA, nil
	case "PTR":
		return TypePTR, nil
	case "MX":
		return TypeMX, nil
	case "TXT":
		return TypeTXT, nil
	case "AAAA":
		return TypeAAAA, nil
	case "SRV":
		return TypeSRV, nil
	case "DNAME":
		return TypeDNAME, nil
	case "DS":
		return TypeDS, nil
	case "RRSIG":
		return TypeRRSIG, nil
	case "NSEC":
		return TypeNSEC, nil
	case "DNSKEY":
		return TypeDNSKEY, nil
	case "HTTPS":
		return TypeHTTPS, nil
	case "ANY":
		return TypeANY, nil
	default:
		val, err := strconv.ParseUint(queryType, 10, 16)
		if err != nil {
			return 0, fmt.Errorf("unsupported query type: %s", queryType)
		}
		return uint16(val), nil
	}
}

func (r *DNSResolver) Query(domain string, queryTypes interface{}, server string, verbose, jsonOutput, followCnames bool) {
	startTime := time.Now()

	records, err := r.Resolve(domain, queryTypes, server, followCnames, 0)
	if err != nil {
		fmt.Fprintf(os.Stderr, "\nError resolving %s: %v\n\n", domain, err)
		return
	}

	if jsonOutput {
		var qtypeStr interface{}
		switch v := queryTypes.(type) {
		case string:
			qtypeStr = v
		case uint16:
			qtypeStr = typeNames[v]
		case []uint16:
			var typeStrs []string
			for _, t := range v {
				typeStrs = append(typeStrs, typeNames[t])
			}
			qtypeStr = typeStrs
		}

		result := map[string]interface{}{
			"domain":     domain,
			"query_type": qtypeStr,
			"records":    records,
			"time_ms":    time.Since(startTime).Seconds() * 1000,
		}

		jsonBytes, err := json.MarshalIndent(result, "", "  ")
		if err != nil {
			fmt.Fprintf(os.Stderr, "Error encoding JSON: %v\n", err)
			return
		}
		fmt.Println(string(jsonBytes))
		return
	}

	var typeStr string
	switch v := queryTypes.(type) {
	case string:
		typeStr = v
	case uint16:
		typeStr = typeNames[v]
	case []uint16:
		var typeStrs []string
		for _, t := range v {
			typeStrs = append(typeStrs, typeNames[t])
		}
		typeStr = strings.Join(typeStrs, ",")
	}

	fmt.Printf("\nDNS %s records for %s:\n", typeStr, domain)

	sections := map[string][]DNSRecord{
		"answer":     {},
		"authority":  {},
		"additional": {},
	}

	for _, rec := range records {
		sections[rec.Section] = append(sections[rec.Section], rec)
	}

	for _, secName := range []string{"answer", "authority", "additional"} {
		if len(sections[secName]) > 0 {
			fmt.Printf("\n;; %s Section:\n", strings.Title(secName))
			for _, rec := range sections[secName] {
				if verbose {
					fmt.Printf("%s\t%s\n", rec.Name, rec.String())
				} else {
					fmt.Println(rec.String())
				}
			}
		}
	}

	elapsed := time.Since(startTime).Seconds() * 1000
	fmt.Printf("\n;; Query time: %.2f ms\n", elapsed)
}

func (r *DNSResolver) GetStats() map[string]int {
	r.statsMu.RLock()
	defer r.statsMu.RUnlock()

	stats := make(map[string]int)
	for k, v := range r.queryStats {
		stats[k] = v
	}
	return stats
}

func (r *DNSResolver) ClearCache() {
	r.Cache.Clear()
}

func validateServerString(serverStr string) (string, error) {
	if strings.HasPrefix(serverStr, "[") {
		bracketEnd := strings.Index(serverStr, "]")
		if bracketEnd == -1 {
			return "", fmt.Errorf("invalid IPv6 address format: %s", serverStr)
		}

		ip := serverStr[1:bracketEnd]
		rest := serverStr[bracketEnd+1:]

		if net.ParseIP(ip) == nil {
			return "", fmt.Errorf("invalid IP address: %s", ip)
		}

		if strings.HasPrefix(rest, ":") {
			portStr := rest[1:]
			if portStr == "" {
				return fmt.Sprintf("[%s]:53", ip), nil
			}
			port, err := strconv.Atoi(portStr)
			if err != nil || port < 1 || port > 65535 {
				return "", fmt.Errorf("invalid port number: %s", portStr)
			}
			return fmt.Sprintf("[%s]:%d", ip, port), nil
		} else {
			if rest != "" {
				return "", fmt.Errorf("invalid IPv6 address format: %s", serverStr)
			}
			return fmt.Sprintf("[%s]:53", ip), nil
		}
	} else {
		parts := strings.Split(serverStr, ":")
		if len(parts) == 2 {
			ip := parts[0]
			portStr := parts[1]

			if net.ParseIP(ip) == nil {
				return "", fmt.Errorf("IPv6 addresses must be in brackets: %s", serverStr)
			}

			port, err := strconv.Atoi(portStr)
			if err != nil || port < 1 || port > 65535 {
				return "", fmt.Errorf("invalid port number: %s", portStr)
			}
			return fmt.Sprintf("%s:%d", ip, port), nil
		} else if len(parts) == 1 {
			ip := parts[0]
			if net.ParseIP(ip) == nil {
				return "", fmt.Errorf("invalid server format: %s", serverStr)
			}
			return fmt.Sprintf("%s:53", ip), nil
		} else {
			return "", fmt.Errorf("invalid server format: %s", serverStr)
		}
	}
}

func getIPv6Servers(servers []string) []string {
	var ipv6Servers []string
	for _, server := range servers {
		if strings.Contains(server, "[") && strings.Contains(server, "]") {
			ipv6Servers = append(ipv6Servers, server)
		}
	}
	return ipv6Servers
}

func getIPv4Servers(servers []string) []string {
	var ipv4Servers []string
	for _, server := range servers {
		if !strings.Contains(server, "[") && !strings.Contains(server, "]") {
			ipv4Servers = append(ipv4Servers, server)
		}
	}
	return ipv4Servers
}

func main() {
	var (
		domain         string
		queryType      string
		server         string
		useTCP         bool
		requestDNSSEC  bool
		noFollowCnames bool
		verbose        bool
		jsonOutput     bool
		debug          bool
		ipv6Only       bool
		ipv4Only       bool
		noCache        bool
		help           bool
	)

	flag.StringVar(&domain, "domain", "", "Domain name to query")
	flag.StringVar(&queryType, "type", "A", "DNS record type (A, AAAA, MX, etc.) or comma-separated list")
	flag.StringVar(&server, "server", "", "Specific DNS server (ip:port)")
	flag.BoolVar(&useTCP, "tcp", false, "Use TCP instead of UDP")
	flag.BoolVar(&requestDNSSEC, "request-dnssec", false, "Set DO bit (request DNSSEC records)")
	flag.BoolVar(&noFollowCnames, "no-follow-cnames", false, "Disable following CNAME records")
	flag.BoolVar(&verbose, "verbose", false, "Verbose output")
	flag.BoolVar(&jsonOutput, "json", false, "Output in JSON format")
	flag.BoolVar(&debug, "debug", false, "Enable debug logging")
	flag.BoolVar(&ipv6Only, "ipv6-only", false, "Use only IPv6 DNS servers")
	flag.BoolVar(&ipv4Only, "ipv4-only", false, "Use only IPv4 DNS servers")
	flag.BoolVar(&noCache, "no-cache", false, "Disable response caching")
	flag.BoolVar(&help, "help", false, "Show help")

	flag.Parse()

	if help {
		fmt.Println("Usage: dns-resolver [options] <domain>")
		fmt.Println("\nOptions:")
		flag.PrintDefaults()
		return
	}

	if domain == "" && len(flag.Args()) > 0 {
		domain = flag.Args()[0]
	}

	if domain == "" {
		fmt.Fprintln(os.Stderr, "Error: Domain name is required")
		os.Exit(1)
	}

	var serverAddr string
	if server != "" {
		validated, err := validateServerString(server)
		if err != nil {
			fmt.Fprintf(os.Stderr, "Error: %v\n", err)
			os.Exit(1)
		}
		serverAddr = validated
	}

	resolver := NewDNSResolver(
		nil, // Use default servers
		3*time.Second,
		3,
		useTCP,
		requestDNSSEC,
		!noCache,
		1024,
	)

	if ipv6Only {
		resolver.DNSServers = getIPv6Servers(resolver.DNSServers)
		if len(resolver.DNSServers) == 0 {
			fmt.Fprintln(os.Stderr, "Error: No IPv6 DNS servers configured")
			os.Exit(1)
		}
	} else if ipv4Only {
		resolver.DNSServers = getIPv4Servers(resolver.DNSServers)
	}

	resolver.Query(
		domain,
		queryType,
		serverAddr,
		verbose,
		jsonOutput,
		!noFollowCnames,
	)
}
