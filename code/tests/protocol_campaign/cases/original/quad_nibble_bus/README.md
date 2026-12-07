# Quad Nibble Bus

Quad Nibble Bus is an original four-lane parallel link. It models the cheap case where a host drives a wide bus and a peripheral latches one nibble per beat, instead of serializing onto a single wire. Parallel transfer keeps the frame short when board routing, not pin count, is the limit.

## Wire contract

- O0..O3 are D0..D3, a four-bit parallel data nibble. There are no separate clock or strobe pins in this bounded trace; each cell is one bus beat of 12 chip cycles (200 ns at 60 MHz), and the receiver is assumed to sample once per beat.
- Framing is sentinel-first. Two beats of `0` are idle. Beat 2 is the sentinel `0xE`, beat 3 is the payload length `n` (1..13). Beats 4..(3+n) are `n` payload nibbles, beat (4+n) is an XOR parity nibble over the length and payload, and two `0` beats close the frame.
- Payload order is transmission order, most significant nibble first. Bit order inside a nibble is lane order O3..O0.
- Role: host-to-peripheral write burst. There is no target response lane, arbitration, or dynamic length negotiation.

## Bounded trace and limits

The image replays one ten-cell push-pull vector. The six active cells contain the sentinel, length `3`, payload `A 3 C`, and parity `6`. The bench checks the exact cycle timing and idle levels. Receiver synchronization and lane skew are outside the trace.

The decoder verifies idle, sentinel, declared length, XOR parity, and the payload. Its negative control flips one payload bit, which the parity check rejects.
