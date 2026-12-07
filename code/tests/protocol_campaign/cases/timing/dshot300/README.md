# `dshot300` — DShot300 digital throttle frame

## What is on the wire

| Item | Value |
|---|---|
| Pin | O0 (push-pull, idle low between frames) |
| Cell period | 25 chip cycles = 416.67 ns at 60 MHz (exact) |
| Cells | 128 (16 bits × 8 cells) |
| Bit time | 3.333 µs (300 kbit/s) |
| High time | 0 = 3 cells (1.25 µs), 1 = 6 cells (2.5 µs) |
| Frame | 11-bit throttle `0x155`, telemetry `0`, CRC `0x2`, MSB first |
| Role | Flight-controller transmitter only |

## Timing derivation

DShot300 has a 3.333 µs bit with 37.5 % / 75 % high times. A 25-cycle cell
(416.67 ns) makes the bit exactly 8 cells, T0H exactly 3 cells and T1H exactly
6 cells, so no timing quantisation is needed. That is 128 cells, inside the
240-cell limit. DShot150 would need 256 cells and is therefore not used.

The CRC is the standard `(v ^ (v>>4) ^ (v>>8)) & 0xF` over the 12-bit
throttle+telemetry field. Bidirectional DShot, ESC replies, arming sequences,
the 3.3–5 V logic level and motor behaviour are out of scope.

## Decoder checks

- Exact 128-cell window and a single O0 signal.
- Each 8-cell bit has one high pulse of exactly 3 or 6 cells followed by low.
- Reassembled throttle and telemetry match the documented frame.
- The 4-bit CRC is recomputed from the decoded 12-bit value.
- Negative control: cell 1 (inside the first, 3-cell high pulse) flipped; the
  pulse becomes 1 cell and must make `decode` raise `AssertionError`.

## References

- [Betaflight, DShot ESC protocol](https://github.com/betaflight/betaflight/wiki/DSHOT-ESC-Protocol) —
  bit rates, T0H/T1H ratios and frame layout.
- [BLHeli documentation](https://github.com/bitdump/BLHeli) — practical DShot
  framing and CRC usage.
- [Jane Street protocol emulator brief](https://blog.janestreet.com/protocol-emulator-asic-competition/) —
  campaign constraints.

Evidence class: timings calculated from the published protocol and checked by
the independent decoder in software only. No RTL, gate-level or hardware run is
claimed here.
