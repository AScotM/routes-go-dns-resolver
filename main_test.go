package main

import (
	"context"
	"encoding/binary"
	"net"
	"testing"
	"time"
)

func TestQuestion(t *testing.T) {
	r := NewDNSResolver(nil, time.Second, 1, false, false, false, 1)
	defer r.Shutdown()
	p, id, e := r.buildQuery("example.com", 1)
	if e != nil {
		t.Fatal(e)
	}
	binary.BigEndian.PutUint16(p[2:4], 0x8180)
	if _, e = r.parseResponse(p, id, 1, "example.com"); e != nil {
		t.Fatal(e)
	}
	if _, e = r.parseResponse(p, id, 1, "other.com"); e == nil {
		t.Fatal("wrong name accepted")
	}
	binary.BigEndian.PutUint16(p[4:6], 0)
	if _, e = r.parseResponse(p, id, 1, "example.com"); e == nil {
		t.Fatal("missing question accepted")
	}
}
func TestAlias(t *testing.T) {
	records := []DNSRecord{{Name: "a", Type: 5, Section: "answer", Data: "b", TTL: 10}, {Name: "b", Type: 1, Section: "answer", TTL: 100}, {Name: "other", Type: 1, Section: "answer", TTL: 100}}
	v, _, _, e := selectAnswers(records, "a", 1, true)
	if e != nil || len(v) != 1 || v[0].TTL != 10 {
		t.Fatal(v, e)
	}
}
func TestCache(t *testing.T) {
	c := NewDNSCache(2)
	p := uint16(10)
	c.Put("a", []DNSRecord{{TTL: 60, Preference: &p, Data: map[string]interface{}{"x": "a"}}})
	v := c.Get("a")
	*v[0].Preference = 20
	v[0].Data.(map[string]interface{})["x"] = "b"
	v = c.Get("a")
	if *v[0].Preference != 10 || v[0].Data.(map[string]interface{})["x"] != "a" {
		t.Fatal(v)
	}
}
func TestMalformedTXT(t *testing.T) {
	if _, e := parseRecordData(TypeTXT, []byte{5, 1}, nil, 0); e == nil {
		t.Fatal("accepted truncated TXT")
	}
}
func TestCompressionLoop(t *testing.T) {
	if _, _, e := parseName([]byte{0xc0, 0}, 0); e == nil {
		t.Fatal("accepted loop")
	}
}
func TestUDP(t *testing.T) {
	c, e := net.ListenPacket("udp", "127.0.0.1:0")
	if e != nil {
		t.Skip(e)
	}
	defer c.Close()
	go func() {
		b := make([]byte, 2048)
		n, a, e := c.ReadFrom(b)
		if e != nil {
			return
		}
		p := b[:n-11]
		binary.BigEndian.PutUint16(p[2:4], 0x8180)
		binary.BigEndian.PutUint16(p[6:8], 1)
		binary.BigEndian.PutUint16(p[10:12], 0)
		p = append(p, 0xc0, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 192, 0, 2, 1)
		c.WriteTo(p, a)
	}()
	r := NewDNSResolver([]string{c.LocalAddr().String()}, time.Second, 1, false, false, true, 10)
	defer r.Shutdown()
	v, e := r.ResolveWithContext(context.Background(), "example.com", uint16(1), "", true, 0)
	if e != nil || len(v) != 1 || v[0].Data != "192.0.2.1" {
		t.Fatal(v, e)
	}
}
