# routes-go-dns-resolver 2.0

Standard-library Go forwarding DNS diagnostic client. Target environment: Go 1.27; locally tested with Go 1.23.2.

## Build and run

```sh
go build -o routes-go-dns-resolver main.go
./routes-go-dns-resolver -system -type A,AAAA example.com
./routes-go-dns-resolver -server 1.1.1.1 -tcp -type MX example.com
./routes-go-dns-resolver -request-dnssec -json -type DNSKEY example.com
./routes-go-dns-resolver -timeout 2s -budget 15s -retries 2 -stats example.com
go test -race -v main.go main_test.go
```

Flags must precede the positional domain. Use `-help` for all options. Default upstreams are public DNS servers; use `-system` for local resolver configuration. Queries are plaintext UDP/TCP. The DO bit requests DNSSEC records but does not validate signatures. Exit 0 indicates successful resolution, 1 invalid configuration, 2 resolution failure (including partial multi-type failures). NO_COLOR disables ANSI headings.

## Changes

Complete question matching for successful responses, opcode and question count checks, expanded-name limits, owner-aware CNAME selection, alias TTL caps, cache cloning, malformed TXT rejection, socket cancellation, bounded query-type fanout, configurable deadlines, system nameserver discovery, upstream counts and sanitized record display.

## Limitations

Forwarding client, not an iterative resolver. No DNSSEC validation, DoT, negative caching, extended EDNS RCODE parsing, full DNSSEC RDATA decoding or latency benchmarking. Cache is process-local. Cross-response alias loops are depth-limited. Live public upstreams and Go 1.27 have not been tested here. GPLv3.
