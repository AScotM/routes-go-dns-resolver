package main

import (
	"container/list"
	"context"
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
	"os/signal"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode"
)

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

	elapsed := time.Since(*r.CacheTime)
	if elapsed.Seconds() > float64(math.MaxInt32) {
		return 0
	}

	elapsedSeconds := int(elapsed.Seconds())
	remaining := int(r.TTL) - elapsedSeconds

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
		if r.Preference != nil && r.Data != nil {
			return fmt.Sprintf("%s\t%d\t%d\t%v", typeStr, ttl, *r.Preference, r.Data)
		}
	case TypeSOA:
		if soa, ok := r.Data.(map[string]interface{}); ok {
			mname, _ := soa["mname"].(string)
			rname, _ := soa["rname"].(string)
			serial, _ := soa["serial"].(uint32)
			refresh, _ := soa["refresh"].(uint32)
			retry, _ := soa["retry"].(uint32)
			expire, _ := soa["expire"].(uint32)
			minimum, _ := soa["minimum"].(uint32)

			return fmt.Sprintf("%s\t%d\t%s %s (%v %v %v %v %v)",
				typeStr, ttl,
				mname, rname,
				serial, refresh, retry,
				expire, minimum)
		}
	case TypeTXT:
		return fmt.Sprintf("%s\t%d\t\"%v\"", typeStr, ttl, r.Data)
	case TypeSRV:
		if srv, ok := r.Data.(map[string]interface{}); ok {
			priority, _ := srv["priority"].(uint16)
			weight, _ := srv["weight"].(uint16)
			port, _ := srv["port"].(uint16)
			target, _ := srv["target"].(string)

			return fmt.Sprintf("%s\t%d\t%v %v %v %s",
				typeStr, ttl,
				priority, weight, port, target)
		}
	default:
		return fmt.Sprintf("%s\t%d\t%v", typeStr, ttl, r.Data)
	}

	return fmt.Sprintf("%s\t%d\tINVALID", typeStr, ttl)
}

type DNSCache struct {
	maxSize int
	cache   map[string]*cacheEntry
	mu      sync.Mutex
	lru     *list.List
}

type cacheEntry struct {
	timestamp time.Time
	records   []DNSRecord
	element   *list.Element
}

func NewDNSCache(maxSize int) *DNSCache {
	if maxSize < 1 {
		maxSize = 1
	}

	return &DNSCache{
		maxSize: maxSize,
		cache:   make(map[string]*cacheEntry),
		lru:     list.New(),
	}
}

func cloneRecord(record DNSRecord, cacheTime *time.Time) DNSRecord {
	cloned := record
	cloned.CacheTime = cacheTime
	if record.Preference != nil {
		v := *record.Preference
		cloned.Preference = &v
	}
	if m, ok := record.Data.(map[string]interface{}); ok {
		copyMap := make(map[string]interface{}, len(m))
		for k, v := range m {
			copyMap[k] = v
		}
		cloned.Data = copyMap
	}
	if record.Rdata != nil {
		cloned.Rdata = append([]byte(nil), record.Rdata...)
	}
	return cloned
}

func (c *DNSCache) Get(key string) []DNSRecord {
	c.mu.Lock()
	defer c.mu.Unlock()

	entry, exists := c.cache[key]
	if !exists {
		return nil
	}

	now := time.Now()
	validRecords := make([]DNSRecord, 0, len(entry.records))
	for _, record := range entry.records {
		elapsed := now.Sub(entry.timestamp)
		if record.TTL == 0 || elapsed >= time.Duration(record.TTL)*time.Second {
			continue
		}
		validRecords = append(validRecords, cloneRecord(record, &entry.timestamp))
	}

	if len(validRecords) == 0 {
		c.removeEntry(entry)
		return nil
	}

	c.lru.MoveToBack(entry.element)
	return validRecords
}

func (c *DNSCache) Put(key string, records []DNSRecord) {
	if len(records) == 0 {
		return
	}

	c.mu.Lock()
	defer c.mu.Unlock()

	if existing, exists := c.cache[key]; exists {
		c.removeEntry(existing)
	}

	now := time.Now()
	stored := make([]DNSRecord, 0, len(records))
	for _, record := range records {
		cloned := cloneRecord(record, nil)
		cloned.TTL = uint32(record.RemainingTTL())
		if cloned.TTL == 0 {
			continue
		}
		stored = append(stored, cloned)
	}

	element := c.lru.PushBack(key)
	c.cache[key] = &cacheEntry{timestamp: now, records: stored, element: element}

	for len(c.cache) > c.maxSize {
		c.evictOldest()
	}
}

func (c *DNSCache) removeEntry(entry *cacheEntry) {
	if entry == nil || entry.element == nil {
		return
	}
	key, _ := entry.element.Value.(string)
	delete(c.cache, key)
	c.lru.Remove(entry.element)
	entry.element = nil
}

func (c *DNSCache) evictOldest() {
	element := c.lru.Front()
	if element == nil {
		return
	}
	key, _ := element.Value.(string)
	if entry, exists := c.cache[key]; exists {
		c.removeEntry(entry)
		return
	}
	c.lru.Remove(element)
}

func (c *DNSCache) Clear() {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.cache = make(map[string]*cacheEntry)
	c.lru.Init()
}

func (c *DNSCache) Size() int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return len(c.cache)
}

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

	shutdownChan chan struct{}
	shutdownOnce sync.Once
	wg           sync.WaitGroup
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
			"[2620:fe::fe]:53",
		}
	}

	resolver := &DNSResolver{
		DNSServers:    servers,
		Timeout:       timeout,
		Retries:       retries,
		UseTCP:        useTCP,
		RequestDNSSEC: requestDNSSEC,
		EnableCache:   enableCache,
		Cache:         NewDNSCache(maxCacheSize),
		queryStats:    make(map[string]int),
		rateLimit:     make(map[string]time.Time),
		shutdownChan:  make(chan struct{}),
	}

	resolver.wg.Add(1)
	go resolver.periodicCleanup()

	return resolver
}

func (r *DNSResolver) Shutdown() {
	r.shutdownOnce.Do(func() {
		close(r.shutdownChan)
	})
	r.wg.Wait()
}

func (r *DNSResolver) periodicCleanup() {
	defer r.wg.Done()

	ticker := time.NewTicker(10 * time.Minute)
	defer ticker.Stop()

	for {
		select {
		case <-ticker.C:
			r.cleanupRateLimit()
		case <-r.shutdownChan:
			return
		}
	}
}

func (r *DNSResolver) cleanupRateLimit() {
	r.rateLimitMu.Lock()
	defer r.rateLimitMu.Unlock()

	cutoff := time.Now().Add(-5 * time.Minute)
	for key, lastTime := range r.rateLimit {
		if lastTime.Before(cutoff) {
			delete(r.rateLimit, key)
		}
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

	if strings.Contains(domain, "..") {
		return false
	}

	if strings.HasPrefix(domain, ".") || strings.HasSuffix(domain, ".") {
		return false
	}

	labels := strings.Split(domain, ".")
	if len(labels) < 1 {
		return false
	}

	for _, label := range labels {
		if len(label) < 1 || len(label) > 63 {
			return false
		}

		if label[0] == '-' || label[len(label)-1] == '-' {
			return false
		}

		for i, ch := range label {
			if !unicode.IsLetter(ch) && !unicode.IsDigit(ch) && ch != '-' {
				if i == 0 && ch == '_' {
					continue
				}
				return false
			}
		}

		if strings.HasPrefix(label, "xn--") {
			continue
		}

		for _, ch := range label {
			if ch < 32 || ch > 126 {
				return false
			}
		}
	}

	return true
}

func (r *DNSResolver) buildQuery(domain string, queryType uint16) ([]byte, uint16, error) {
	if domain != "." {
		domain = strings.TrimSuffix(domain, ".")
	}
	if domain != "." && !r.isValidDomain(domain) {
		return nil, 0, fmt.Errorf("invalid domain name: %s", domain)
	}

	tid := make([]byte, 2)
	if _, err := rand.Read(tid); err != nil {
		return nil, 0, fmt.Errorf("failed to generate transaction ID: %w", err)
	}
	transactionID := binary.BigEndian.Uint16(tid)

	flags := uint16(0x0100)
	header := make([]byte, 12)
	binary.BigEndian.PutUint16(header[0:2], transactionID)
	binary.BigEndian.PutUint16(header[2:4], flags)
	binary.BigEndian.PutUint16(header[4:6], 1)
	binary.BigEndian.PutUint16(header[6:8], 0)
	binary.BigEndian.PutUint16(header[8:10], 0)
	binary.BigEndian.PutUint16(header[10:12], 1)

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
	binary.BigEndian.PutUint16(question[2:4], 1)

	edns := make([]byte, 11)
	edns[0] = 0
	binary.BigEndian.PutUint16(edns[1:3], 41)
	binary.BigEndian.PutUint16(edns[3:5], 1232)

	ednsFlags := uint32(0)
	if r.RequestDNSSEC {
		ednsFlags |= 0x00008000
	}
	binary.BigEndian.PutUint32(edns[5:9], ednsFlags)
	binary.BigEndian.PutUint16(edns[9:11], 0)

	query := append(header, qname...)
	query = append(query, question...)
	query = append(query, edns...)

	return query, transactionID, nil
}

func parseName(data []byte, offset int) (string, int, error) {
	return parseNameWithLimit(data, offset, len(data))
}

func parseNameWithLimit(data []byte, offset, initialEnd int) (string, int, error) {
	if offset < 0 || offset >= len(data) {
		return "", offset, errors.New("offset beyond packet length")
	}
	if initialEnd < offset || initialEnd > len(data) {
		return "", offset, errors.New("invalid DNS name boundary")
	}

	var labels []string
	seenPointers := make(map[int]bool)
	const maxJumps = 50
	jumpCount := 0
	nextOffset := -1
	jumped := false

	for {
		if offset >= len(data) {
			return "", offset, errors.New("offset beyond packet length")
		}
		if !jumped && offset >= initialEnd {
			return "", offset, errors.New("DNS name exceeds record data")
		}

		length := int(data[offset])

		if length == 0 {
			if !jumped {
				nextOffset = offset + 1
			}
			name := strings.Join(labels, ".")
			if name == "" {
				name = "."
			}
			return name, nextOffset, nil
		}

		if (length & 0xC0) == 0xC0 {
			if offset+1 >= len(data) {
				return "", offset, errors.New("invalid DNS pointer offset")
			}
			if !jumped && offset+2 > initialEnd {
				return "", offset, errors.New("DNS pointer exceeds record data")
			}

			pointer := int(binary.BigEndian.Uint16(data[offset:offset+2])) & 0x3FFF
			if pointer >= len(data) {
				return "", offset, errors.New("DNS pointer out of bounds")
			}
			if seenPointers[pointer] {
				return "", offset, errors.New("DNS compression loop detected")
			}
			seenPointers[pointer] = true

			jumpCount++
			if jumpCount > maxJumps {
				return "", offset, errors.New("too many DNS pointer jumps")
			}

			if !jumped {
				nextOffset = offset + 2
				jumped = true
			}
			offset = pointer
			continue
		}

		if length&0xC0 != 0 {
			return "", offset, fmt.Errorf("invalid DNS label type: 0x%02x", length)
		}
		if length > 63 {
			return "", offset, fmt.Errorf("invalid label length: %d", length)
		}

		offset++
		end := offset + length
		if end > len(data) {
			return "", offset, errors.New("DNS label length exceeds packet size")
		}
		if !jumped && end > initialEnd {
			return "", offset, errors.New("DNS label exceeds record data")
		}

		labelBytes := data[offset:end]
		for _, b := range labelBytes {
			if b < 32 || b > 126 {
				return "", offset, fmt.Errorf("invalid character in label at offset %d", offset)
			}
		}

		labels = append(labels, string(labelBytes))
		size := 1
		for _, label := range labels {
			size += len(label) + 1
		}
		if size > 255 {
			return "", offset, errors.New("expanded DNS name too long")
		}
		offset = end
		if !jumped {
			nextOffset = offset
		}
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
		exchange, _, err := parseNameWithLimit(packet, rdataStart+2, rdataStart+len(rdata))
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
		target, _, err := parseNameWithLimit(packet, rdataStart+6, rdataStart+len(rdata))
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
		target, _, err := parseNameWithLimit(packet, rdataStart, rdataStart+len(rdata))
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
			if txtLen < 0 {
				return nil, errors.New("invalid TXT length")
			}
			if pos+txtLen > len(rdata) {
				return nil, errors.New("truncated TXT segment")
			}
			parts = append(parts, string(rdata[pos:pos+txtLen]))
			pos += txtLen
		}
		return strings.Join(parts, ""), nil

	case TypeSOA:
		offset := rdataStart
		mname, offset, err := parseNameWithLimit(packet, offset, rdataStart+len(rdata))
		if err != nil {
			return nil, err
		}
		rname, offset, err := parseNameWithLimit(packet, offset, rdataStart+len(rdata))
		if err != nil {
			return nil, err
		}
		rdataEnd := rdataStart + len(rdata)
		if offset < rdataStart || offset+20 > rdataEnd || offset+20 > len(packet) {
			return nil, errors.New("SOA numeric fields exceed RDATA boundary")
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

func (r *DNSResolver) parseResponse(data []byte, tid uint16, queryType uint16, domain string) ([]DNSRecord, error) {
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

	if flags&0x7800 != 0 || qdcount != 1 {
		return nil, errors.New("invalid response opcode or question count")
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

	authoritative := (flags>>10)&1 == 1
	if authoritative {
		fmt.Fprintf(os.Stderr, "Response is authoritative\n")
	}

	truncated := (flags>>9)&1 == 1
	if truncated {
		return nil, errors.New("truncated DNS response (TC=1)")
	}

	totalRRs := int(qdcount) + int(ancount) + int(nscount) + int(arcount)
	if totalRRs > 1000 {
		return nil, fmt.Errorf("excessive RR count: %d", totalRRs)
	}

	offset := 12

	for i := 0; i < int(qdcount); i++ {
		questionName, nextOffset, err := parseName(data, offset)
		if err != nil {
			return nil, err
		}
		offset = nextOffset
		if offset+4 > len(data) {
			return nil, errors.New("question section truncated")
		}
		respType := binary.BigEndian.Uint16(data[offset : offset+2])
		if !strings.EqualFold(questionName, domain) || binary.BigEndian.Uint16(data[offset+2:offset+4]) != 1 {
			return nil, errors.New("response question mismatch")
		}
		if respType != queryType {
			return nil, fmt.Errorf("response type mismatch: expected %d, got %d", queryType, respType)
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
				return nil, fmt.Errorf("RR data exceeds packet size: section=%s index=%d name=%q type=%d class=%d ttl=%d rdlength=%d offset=%d packet=%d", section.name, i, name, rtype, rclass, ttl, rdlength, offset, len(data))
			}

			rdata := data[offset : offset+int(rdlength)]
			rdataStart := offset
			offset += int(rdlength)

			if rclass != 1 {
				continue
			}
			if (rtype == TypeA && rdlength != 4) || (rtype == TypeAAAA && rdlength != 16) {
				return nil, fmt.Errorf("invalid address RDATA length: section=%s name=%q type=%d length=%d", section.name, name, rtype, rdlength)
			}

			record := DNSRecord{
				Name:     name,
				Type:     rtype,
				TypeName: recordTypeName(rtype),
				TTL:      ttl,
				Section:  section.name,
				Rdata:    rdata,
			}

			parsedData, err := parseRecordData(rtype, rdata, data, rdataStart)
			if err != nil {
				return nil, fmt.Errorf("malformed record %s: %w", name, err)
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

func writeAll(w io.Writer, data []byte) error {
	for len(data) > 0 {
		n, err := w.Write(data)
		if err != nil {
			return err
		}
		if n == 0 {
			return io.ErrUnexpectedEOF
		}
		data = data[n:]
	}
	return nil
}

func (r *DNSResolver) sendTCPQuery(ctx context.Context, query []byte, server string) ([]byte, error) {
	if len(query) > 65535 {
		return nil, errors.New("DNS query too large for TCP framing")
	}

	dialer := &net.Dialer{
		Timeout:   r.Timeout,
		KeepAlive: 30 * time.Second,
	}

	conn, err := dialer.DialContext(ctx, "tcp", server)
	if err != nil {
		return nil, err
	}
	defer conn.Close()
	stop := context.AfterFunc(ctx, func() { conn.Close() })
	defer stop()

	deadline, ok := ctx.Deadline()
	if !ok {
		deadline = time.Now().Add(r.Timeout)
	}
	if err := conn.SetDeadline(deadline); err != nil {
		return nil, err
	}

	length := make([]byte, 2)
	binary.BigEndian.PutUint16(length, uint16(len(query)))

	if err := writeAll(conn, length); err != nil {
		return nil, err
	}
	if err := writeAll(conn, query); err != nil {
		return nil, err
	}

	if _, err := io.ReadFull(conn, length); err != nil {
		return nil, err
	}

	responseLength := binary.BigEndian.Uint16(length)
	if responseLength < 12 {
		return nil, errors.New("DNS TCP response too short")
	}

	response := make([]byte, int(responseLength))
	if _, err := io.ReadFull(conn, response); err != nil {
		return nil, err
	}

	return response, nil
}

func (r *DNSResolver) sendUDPQuery(ctx context.Context, query []byte, server string) ([]byte, error) {
	dialer := &net.Dialer{
		Timeout: r.Timeout,
	}

	conn, err := dialer.DialContext(ctx, "udp", server)
	if err != nil {
		return nil, err
	}
	defer conn.Close()
	stop := context.AfterFunc(ctx, func() { conn.Close() })
	defer stop()

	deadline, ok := ctx.Deadline()
	if !ok {
		deadline = time.Now().Add(r.Timeout)
	}
	if err := conn.SetDeadline(deadline); err != nil {
		return nil, err
	}

	if err := writeAll(conn, query); err != nil {
		return nil, err
	}

	response := make([]byte, 65535)
	n, err := conn.Read(response)
	if err != nil {
		return nil, err
	}

	return response[:n], nil
}

func waitForContext(ctx context.Context, delay time.Duration) error {
	if delay <= 0 {
		return nil
	}

	timer := time.NewTimer(delay)
	defer timer.Stop()

	select {
	case <-timer.C:
		return nil
	case <-ctx.Done():
		return ctx.Err()
	}
}

func (r *DNSResolver) waitForRateLimit(ctx context.Context, server string) error {
	const interval = 100 * time.Millisecond
	now := time.Now()

	r.rateLimitMu.Lock()
	scheduled := now
	if lastTime, exists := r.rateLimit[server]; exists {
		nextAllowed := lastTime.Add(interval)
		if nextAllowed.After(scheduled) {
			scheduled = nextAllowed
		}
	}
	r.rateLimit[server] = scheduled
	r.rateLimitMu.Unlock()

	return waitForContext(ctx, time.Until(scheduled))
}

func (r *DNSResolver) sendQuery(ctx context.Context, query []byte, server string) ([]byte, error) {
	if err := r.waitForRateLimit(ctx, server); err != nil {
		return nil, err
	}

	r.statsMu.Lock()
	r.queryStats[server]++
	r.statsMu.Unlock()

	if r.UseTCP {
		return r.sendTCPQuery(ctx, query, server)
	}

	response, err := r.sendUDPQuery(ctx, query, server)
	if err != nil {
		return nil, err
	}

	if len(response) >= 12 {
		flags := binary.BigEndian.Uint16(response[2:4])
		if (flags>>9)&1 == 1 {
			fmt.Fprintln(os.Stderr, "Response truncated, retrying with TCP")
			return r.sendTCPQuery(ctx, query, server)
		}
	}

	return response, nil
}

func (r *DNSResolver) getCacheKey(domain string, queryType uint16, server string) string {
	keyParts := []string{
		domain,
		fmt.Sprintf("%d", queryType),
		server,
		fmt.Sprintf("%v", r.UseTCP),
		fmt.Sprintf("%v", r.RequestDNSSEC),
	}
	return strings.Join(keyParts, ":")
}

func (r *DNSResolver) ResolveWithContext(ctx context.Context, domain string, queryTypes interface{}, server string, followCnames bool, cnameDepth int) ([]DNSRecord, error) {
	if cnameDepth > 15 {
		return nil, errors.New("too many CNAME redirects (max 15)")
	}

	if domain != "." {
		domain = strings.ToLower(strings.TrimSuffix(domain, "."))
	}
	if !r.isValidDomain(domain) {
		return nil, fmt.Errorf("invalid domain format: %s", domain)
	}

	var types []uint16
	switch v := queryTypes.(type) {
	case string:
		if strings.Contains(v, ",") {
			typeStrs := strings.Split(v, ",")
			for _, typeStr := range typeStrs {
				select {
				case <-ctx.Done():
					return nil, ctx.Err()
				default:
				}

				qt, err := r.parseQueryType(strings.TrimSpace(typeStr))
				if err != nil {
					return nil, err
				}
				types = append(types, qt)
			}
		} else {
			qt, err := r.parseQueryType(strings.TrimSpace(v))
			if err != nil {
				return nil, err
			}
			types = []uint16{qt}
		}
	case uint16:
		types = []uint16{v}
	case []uint16:
		types = append([]uint16(nil), v...)
	default:
		return nil, errors.New("invalid query type")
	}

	if len(types) == 0 {
		return nil, errors.New("at least one query type is required")
	}

	if len(types) > 32 {
		return nil, errors.New("maximum 32 query types")
	}
	if len(types) > 1 {
		var allRecords []DNSRecord
		var mu sync.Mutex
		var wg sync.WaitGroup
		errCh := make(chan error, len(types))

		for _, qt := range types {
			select {
			case <-ctx.Done():
				return nil, ctx.Err()
			default:
			}

			wg.Add(1)
			go func(qt uint16) {
				defer wg.Done()

				records, err := r.ResolveWithContext(ctx, domain, qt, server, followCnames, cnameDepth)
				if err != nil {
					errCh <- err
					return
				}

				mu.Lock()
				allRecords = append(allRecords, records...)
				mu.Unlock()
			}(qt)
		}

		wg.Wait()
		close(errCh)

		if len(errCh) == 0 {
			return allRecords, nil
		}

		var errs []string
		for err := range errCh {
			errs = append(errs, err.Error())
		}
		return nil, fmt.Errorf("all queries failed: %s", strings.Join(errs, "; "))
	}

	queryType := types[0]
	servers := []string{server}
	if server == "" {
		servers = append([]string(nil), r.DNSServers...)
	}
	if len(servers) == 0 {
		return nil, errors.New("no DNS servers configured")
	}

	var lastErrors []string

	for attempt := 0; attempt < r.Retries; attempt++ {
		select {
		case <-ctx.Done():
			return nil, ctx.Err()
		default:
		}

		for _, currentServer := range servers {
			if currentServer == "" {
				continue
			}

			select {
			case <-ctx.Done():
				return nil, ctx.Err()
			default:
			}

			cacheKey := ""
			if r.EnableCache {
				cacheKey = r.getCacheKey(domain, queryType, currentServer)
				if cached := r.Cache.Get(cacheKey); cached != nil {
					fmt.Fprintf(os.Stderr, "Cache hit for %s (%s) via %s\n", domain, typeNames[queryType], currentServer)
					return cached, nil
				}
			}

			startTime := time.Now()
			query, tid, err := r.buildQuery(domain, queryType)
			if err != nil {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: %v", currentServer, err))
				continue
			}

			attemptCtx, cancel := context.WithTimeout(ctx, r.Timeout)
			response, err := r.sendQuery(attemptCtx, query, currentServer)
			cancel()
			if err != nil {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: %v", currentServer, err))
				continue
			}

			records, err := r.parseResponse(response, tid, queryType, domain)
			if err != nil {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: %v", currentServer, err))
				continue
			}

			if len(records) == 0 {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: no records in response", currentServer))
				continue
			}

			finalRecords, target, aliasTTL, chainErr := selectAnswers(records, domain, queryType, followCnames)
			if chainErr != nil {
				lastErrors = append(lastErrors, chainErr.Error())
				continue
			}
			if len(finalRecords) == 0 && target != "" {
				resolved, err := r.ResolveWithContext(ctx, target, queryType, currentServer, true, cnameDepth+1)
				if err != nil {
					lastErrors = append(lastErrors, err.Error())
					continue
				}
				finalRecords = limitTTL(resolved, aliasTTL)
			}

			if len(finalRecords) == 0 {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: no matching answer records", currentServer))
				continue
			}

			elapsed := time.Since(startTime).Seconds() * 1000
			fmt.Fprintf(os.Stderr, "Resolved %s (%s) via %s in %.2fms\n",
				domain, typeNames[queryType], currentServer, elapsed)

			if cacheKey != "" {
				r.Cache.Put(cacheKey, finalRecords)
			}

			return finalRecords, nil
		}

		if attempt < r.Retries-1 {
			delay := time.Second << attempt
			if err := waitForContext(ctx, delay); err != nil {
				return nil, err
			}
		}
	}

	return nil, fmt.Errorf("all %d attempts failed. Errors: %s", r.Retries, strings.Join(lastErrors, "; "))
}

func (r *DNSResolver) Resolve(domain string, queryTypes interface{}, server string, followCnames bool, cnameDepth int) ([]DNSRecord, error) {
	ctx := context.Background()
	return r.ResolveWithContext(ctx, domain, queryTypes, server, followCnames, cnameDepth)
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

func (r *DNSResolver) Query(ctx context.Context, domain string, queryTypes interface{}, server string, verbose, jsonOutput, followCnames bool) error {
	startTime := time.Now()

	records, err := r.ResolveWithContext(ctx, domain, queryTypes, server, followCnames, 0)
	if err != nil {
		fmt.Fprintf(os.Stderr, "\nError resolving %s: %v\n\n", domain, err)
		return err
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
			return err
		}
		fmt.Println(string(jsonBytes))
		return nil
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

	fmt.Printf("\n%s\n", heading("ROUTES / DNS RESOLUTION ENGINE"))
	fmt.Printf("Query: %s  Type: %s\n", safeText(domain), safeText(typeStr))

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
			title := strings.ToUpper(secName[:1]) + secName[1:]
			fmt.Printf("\n;; %s Section:\n", title)
			for _, rec := range sections[secName] {
				if verbose {
					fmt.Printf("%s\t%s\n", safeText(rec.Name), safeText(rec.String()))
				} else {
					fmt.Println(safeText(rec.String()))
				}
			}
		}
	}

	elapsed := time.Since(startTime).Seconds() * 1000
	fmt.Printf("\n;; Query time: %.2f ms\n", elapsed)
	return nil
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
			if err != nil || port < 0 || port > 65535 {
				return "", fmt.Errorf("invalid port number: %s", portStr)
			}
			if port == 0 {
				port = 53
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
			if err != nil || port < 0 || port > 65535 {
				return "", fmt.Errorf("invalid port number: %s", portStr)
			}
			if port == 0 {
				port = 53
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

func main() { os.Exit(run()) }
func run() int {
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

	timeout := flag.Duration("timeout", 3*time.Second, "Per-attempt timeout")
	retries := flag.Int("retries", 3, "Attempts per upstream")
	budget := flag.Duration("budget", 30*time.Second, "Overall query deadline")
	cacheSize := flag.Int("cache-size", 1024, "Maximum cache entries")
	stats := flag.Bool("stats", false, "Print upstream query counts to stderr")
	system := flag.Bool("system", false, "Use nameservers from /etc/resolv.conf")
	flag.Parse()
	if *timeout <= 0 || *budget <= 0 || *retries < 1 || *retries > 8 || *cacheSize < 1 || *cacheSize > 100000 {
		fmt.Fprintln(os.Stderr, "Invalid resource limits")
		return 1
	}

	if help {
		fmt.Println("Usage: dns-resolver [options] <domain>")
		fmt.Println("\nOptions:")
		flag.PrintDefaults()
		return 0
	}

	if domain == "" && len(flag.Args()) > 0 {
		domain = flag.Args()[0]
	}

	if domain == "" {
		fmt.Fprintln(os.Stderr, "Error: Domain name is required")
		return 1
	}

	if ipv4Only && ipv6Only {
		fmt.Fprintln(os.Stderr, "Error: --ipv4-only and --ipv6-only cannot be used together")
		return 1
	}

	var serverAddr string
	if server != "" {
		validated, err := validateServerString(server)
		if err != nil {
			fmt.Fprintf(os.Stderr, "Error: %v\n", err)
			return 1
		}
		if ipv6Only && !strings.HasPrefix(validated, "[") {
			fmt.Fprintln(os.Stderr, "Error: --ipv6-only requires an IPv6 DNS server")
			return 1
		}
		if ipv4Only && strings.HasPrefix(validated, "[") {
			fmt.Fprintln(os.Stderr, "Error: --ipv4-only requires an IPv4 DNS server")
			return 1
		}
		serverAddr = validated
	}

	var servers []string
	if *system {
		var err error
		servers, err = systemServers()
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 1
		}
	}
	resolver := NewDNSResolver(
		servers,
		*timeout,
		*retries,
		useTCP,
		requestDNSSEC,
		!noCache,
		*cacheSize,
	)

	defer resolver.Shutdown()

	if ipv6Only {
		resolver.DNSServers = getIPv6Servers(resolver.DNSServers)
		if len(resolver.DNSServers) == 0 {
			fmt.Fprintln(os.Stderr, "Error: No IPv6 DNS servers configured")
			return 1
		}
	} else if ipv4Only {
		resolver.DNSServers = getIPv4Servers(resolver.DNSServers)
	}

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()
	ctx, cancel := context.WithTimeout(ctx, *budget)
	defer cancel()
	err := resolver.Query(ctx,
		domain,
		queryType,
		serverAddr,
		verbose,
		jsonOutput,
		!noFollowCnames,
	)
	if *stats || debug {
		counts := resolver.GetStats()
		keys := make([]string, 0, len(counts))
		for k := range counts {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		for _, k := range keys {
			fmt.Fprintf(os.Stderr, "Upstream %s: %d queries\n", k, counts[k])
		}
	}
	if err != nil {
		return 2
	}
	return 0
}

func recordTypeName(t uint16) string {
	if n, ok := typeNames[t]; ok {
		return n
	}
	return fmt.Sprintf("TYPE%d", t)
}
func safeText(s string) string {
	return strings.Map(func(r rune) rune {
		if unicode.IsControl(r) && r != '\t' {
			return '�'
		}
		return r
	}, s)
}
func heading(s string) string {
	info, err := os.Stdout.Stat()
	if err == nil && info.Mode()&os.ModeCharDevice != 0 && os.Getenv("NO_COLOR") == "" && os.Getenv("TERM") != "dumb" {
		return "\x1b[1;36m" + s + "\x1b[0m"
	}
	return s
}
func systemServers() ([]string, error) {
	data, err := os.ReadFile("/etc/resolv.conf")
	if err != nil {
		return nil, err
	}
	var servers []string
	for _, line := range strings.Split(string(data), "\n") {
		f := strings.Fields(line)
		if len(f) >= 2 && f[0] == "nameserver" && net.ParseIP(f[1]) != nil {
			servers = append(servers, net.JoinHostPort(f[1], "53"))
		}
	}
	if len(servers) == 0 {
		return nil, errors.New("no system nameservers")
	}
	return servers, nil
}
func limitTTL(records []DNSRecord, ttl uint32) []DNSRecord {
	out := make([]DNSRecord, 0, len(records))
	for _, r := range records {
		c := cloneRecord(r, nil)
		c.TTL = uint32(r.RemainingTTL())
		if c.TTL > ttl {
			c.TTL = ttl
		}
		out = append(out, c)
	}
	return out
}
func selectAnswers(records []DNSRecord, domain string, typ uint16, follow bool) ([]DNSRecord, string, uint32, error) {
	current := strings.ToLower(domain)
	seen := map[string]bool{}
	ttl := uint32(0xffffffff)
	for depth := 0; depth < 16; depth++ {
		if seen[current] {
			return nil, "", 0, errors.New("CNAME loop")
		}
		seen[current] = true
		var matches []DNSRecord
		var alias string
		for _, r := range records {
			if r.Section != "answer" || !strings.EqualFold(r.Name, current) {
				continue
			}
			if r.Type == typ || typ == TypeANY {
				matches = append(matches, r)
			}
			if r.Type == TypeCNAME {
				target, ok := r.Data.(string)
				if !ok {
					return nil, "", 0, errors.New("invalid alias")
				}
				if alias != "" && !strings.EqualFold(alias, target) {
					return nil, "", 0, errors.New("conflicting aliases")
				}
				alias = target
				if r.TTL < ttl {
					ttl = r.TTL
				}
			}
		}
		if len(matches) > 0 {
			return limitTTL(matches, ttl), "", ttl, nil
		}
		if !follow || alias == "" {
			if current != strings.ToLower(domain) {
				return nil, current, ttl, nil
			}
			return nil, "", ttl, nil
		}
		current = strings.ToLower(alias)
	}
	return nil, "", 0, errors.New("alias depth exceeded")
}
