# `dmx512_slot` — DMX512 break, start code and one slot

## What is on the wire

| Item | Value |
|---|---|
| Pin | O0 (logic-level single-ended waveform) |
| Cell period | 240 chip cycles = 4 µs at 60 MHz (exact) |
| Cells | 48 |
| Bit time | 4 µs (250 kbit/s, exact) |
| Break | 23 cells = 92 µs (the standard minimum) |
| MAB | 3 cells = 12 µs (the standard minimum) |
| Framing | 8N2: start 0, 8 data LSB first, two stop 1s |
| Payload | null start code `0x00`, slot 1 = `0x7F` |
| Role | Console/controller transmitter only |

## Timing derivation

DMX512's 250 kbit/s bit is exactly 240 chip cycles, so nothing is quantised.
The minimum break (92 µs) and mark-after-break (12 µs) are used, followed by
one start code and one slot. The frame is 48 cells, well inside the 240-cell
limit. A full 512-slot universe would need thousands of cells and is not
attempted.

This is a bounded fragment of a universe. The differential RS-485 physical
layer, termination, isolated DMX, refresh rate, multiple slots and receiver are
out of scope. DMX512 also exists in the Score library
(`code/score/lib/dmx512.score`); this is a separate campaign vector with a
single slot.

## Decoder checks

- Exact 48-cell window and a single O0 signal.
- Break ≥ 23 cells and MAB ≥ 3 cells (the standard minima).
- Both bytes have a start bit, constant 4 µs data bits (no edge inside a bit),
  LSB-first data and two stop bits.
- Start code is `0x00` and slot 1 is `0x7F`.
- Negative control: cell 40 (inside slot data bit 2) flipped, splitting that
  bit and must make `decode` raise `AssertionError`.

## References

- [ANSI E1.11 / ESTA DMX512-A](https://tsp.esta.org/tsp/documents/docs/ANSI-ESTA_E1-11_2008.pdf) —
  break, MAB, start code, 8N2 slot timing and 250 kbit/s rate.
- [ESTA DMX512 resources](https://www.esta.org/TP_CP_Program/dmx512.htm) —
  standard overview.
- [Jane Street protocol emulator brief](https://blog.janestreet.com/protocol-emulator-asic-competition/) —
  campaign constraints.

Evidence class: timings calculated from the published standard and checked by
the independent decoder in software only. No RTL, gate-level or hardware run is
claimed here.
