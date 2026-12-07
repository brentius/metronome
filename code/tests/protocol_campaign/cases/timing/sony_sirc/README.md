# `sony_sirc` — Sony SIRC 12-bit infrared frame

## What is on the wire

| Item | Value |
|---|---|
| Pin | O0 (push-pull envelope) |
| Cell period | 6000 chip cycles = 100 µs at 60 MHz (calculated) |
| Cells | 210 |
| Header | 2.4 ms mark, 0.6 ms space |
| Bits | 12 pulse-width bits: 0 = 0.6 ms mark, 1 = 1.2 ms mark, each followed by 0.6 ms space |
| Payload | command `0x15` (7 bits, LSB first), device `0x1A` (5 bits, LSB first) |
| Role | Transmitter waveform only |

## Timing derivation

The 100 µs cell divides every SIRC interval exactly: 2.4 ms = 24 cells,
1.2 ms = 12 cells, 0.6 ms = 6 cells. The chosen payload has six 1 bits, so the
frame is 30 + 12×12 + 6×6 = 210 cells, within the 240-cell limit. The full
SIRC frame is represented; only repeats and the idle gap between frames are
omitted.

The 40 kHz carrier is **not** modelled. Mark cells represent a driven IR
envelope, not a modulated LED current, and no optical receiver or AGC is
claimed.

## Decoder checks

- Exact 210-cell window and a single O0 signal.
- 24-cell header mark followed by a 6-cell space.
- Each data mark is exactly 6 or 12 cells with a 6-cell inter-bit space.
- Command and device fields match the documented payload.
- Negative control: cell 50 (inside the 6-cell mark of command bit 1) flipped,
  which shortens that mark to 2 cells and must make `decode` raise
  `AssertionError`.

## References

- [SB-Projects, Sony SIRC protocol](https://www.sbprojects.net/knowledge/ir/sirc.php) —
  header and pulse-width bit definitions.
- [Vishay, Data Formats for IR Remote Control](https://www.vishay.com/docs/80071/dataform.pdf) —
  consumer IR envelope context.
- [Jane Street protocol emulator brief](https://blog.janestreet.com/protocol-emulator-asic-competition/) —
  campaign constraints.

Evidence class: timings calculated from the published protocol and checked by
the independent decoder in software only. No RTL, gate-level or hardware run is
claimed here.
