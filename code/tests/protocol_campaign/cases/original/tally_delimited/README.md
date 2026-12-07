# Tally Delimited

Tally Delimited is an original single-wire framing idea: the frame delimiter itself carries the payload length. A receiver measures the length of the leading run of ones and immediately knows how many payload bytes to collect, so no separate length byte or terminator is needed. It suits very small sensor nodes where every header bit costs power.

## Wire contract

- O0 carries the frame. Each cell is 12 chip cycles (200 ns at 60 MHz).
- Two `0` cells are idle. Then a tally run of `k` `1` cells declares `k` payload bytes (`1..5` here, 3 in the trace). Two `0` cells separate the delimiter from the body. The body is `k` bytes, each sent LSB first, one cell per bit. One parity cell follows (XOR of all body bits), then at least two `0` cells.
- Payload is `2F 81 5A` with tally `3`. There is no address, sequencing, target response or retry.

## Bounded trace and limits

The decoder recovers `k` from the run, derives the expected frame length from it, checks the gap, parity and tail, then reassembles the bytes. Its negative control removes one delimiter cell, so the decoded tally no longer matches the payload that follows.

Because the delimiter and payload are on one wire, the trace assumes the receiver has already found the idle level; it does not handle a mid-frame loss of sync or a hostile run of ones inside payload bytes that could be mistaken for the next delimiter without the gap rule. Only one frame and one payload length are replayed.
