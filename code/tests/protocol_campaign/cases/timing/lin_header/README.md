# `lin_header` — LIN 2.x header (break, sync, PID)

## What is on the wire

| Item | Value |
|---|---|
| Pin | O0 (single-wire, dominant low / recessive high) |
| Cell period | 625 chip cycles = 10.4167 µs at 60 MHz (calculated) |
| Cells | 170 |
| Bit time | 5 cells = 52.083 µs (19.2 kbit/s, exact) |
| Break | 65 cells low = 13 bit times, then one recessive delimiter bit |
| Sync | 8N1 byte `0x55`, LSB first |
| PID | 8N1 byte `0x6A`: identifier `0x2A` + two parity bits |
| Role | Master header transmitter only |

## Timing derivation

LIN's common 19.2 kbit/s rate has a 52.083 µs bit; five 625-cycle cells match
that exactly. The header is 65 + 5 + 2 × 50 = 170 cells, within the 240-cell
limit. The break is the minimum 13 dominant bit times. The PID parity bits are
P0 = ID0⊕ID1⊕ID2⊕ID4 and P1 = ¬(ID1⊕ID3⊕ID4⊕ID5), giving `0x6A` for
identifier `0x2A`.

This is the header only. Slave response, checksum, scheduling, transceiver
levels (12 V bus), and the physical-layer dominant/recessive arbitration are
out of scope. The waveform is logic-level only.

## Decoder checks

- Exact 170-cell window and a single O0 signal.
- Break of 13 dominant bit times and a one-bit recessive delimiter.
- Both bytes have a dominant start bit, constant 5-cell data bits (no edge
  inside a bit), LSB-first data, and a recessive stop bit.
- Sync equals `0x55`; PID equals `0x6A` with both parity bits recomputed from
  the identifier.
- Negative control: cell 80 (inside sync data bit 1) flipped, splitting that
  bit block and must make `decode` raise `AssertionError`.

## References

- [LIN Consortium, LIN specification package 2.2A](https://www.lin-subbus.org/) —
  header structure, break length and PID parity.
- [NXP, LIN protocol overview](https://www.nxp.com/docs/en/application-note/AN10365.pdf) —
  break/sync/PID field details.
- [Jane Street protocol emulator brief](https://blog.janestreet.com/protocol-emulator-asic-competition/) —
  campaign constraints.

Evidence class: timings calculated from the published protocol and checked by
the independent decoder in software only. No RTL, gate-level or hardware run is
claimed here.
