# `irda_sir` — IrDA SIR 115.2 kbit/s frame

## What is on the wire

| Item | Value |
|---|---|
| Pin | O0 (LED pulse envelope, active high) |
| Cell period | 33 chip cycles = 0.55 µs at 60 MHz |
| Cells | 160 (10 bits × 16 cells) |
| Bit time | 16 cells = 8.8 µs (nominal 8.68 µs) |
| Pulse | 3 cells = 1.65 µs for a logic 0 (nominal 1.63 µs) |
| Framing | start 0, byte `0x4B` LSB first, stop 1; logic 1 has no pulse |
| Role | Transmitter pulse envelope only |

## Timing derivation

Sixteen cells per bit preserve the exact 3/16 pulse ratio. At 60 MHz, 33 cycles
per cell is the nearest integer to 32.55, so each bit and pulse is about 1.38%
longer than nominal. The frame uses 160 cells.

Only the optical pulse envelope is modelled. The IR LED, photodiode, 3/16
pulse-width tolerance, receiver AGC and framing error handling are out of
scope.

## Decoder checks

- Exact 160-cell window and a single O0 signal.
- Each 16-cell slot has a uniform 3-cell pulse window followed by 13 idle
  cells, so no pulse can straddle a bit boundary.
- Start bit is 0, stop bit is 1, and the eight data bits recover `0x4B`.
- Negative control: cell 1 (inside the start-bit pulse) flipped, making the
  pulse non-uniform and must raise `AssertionError`.

## References

- [Microchip MCP2120 infrared encoder and decoder](https://www.microchip.com/en-us/product/MCP2120) for the 115.2 kbit/s rate and 1.63 µs pulse.
- [Jane Street protocol emulator brief](https://blog.janestreet.com/protocol-emulator-asic-competition/) —
  campaign constraints.

Evidence class: timings calculated from the published protocol and checked by
the independent decoder in software only. No RTL, gate-level or hardware run is
claimed here.
