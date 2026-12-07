# `ws2812_pixel` — WS2812/NeoPixel one-pixel frame

## What is on the wire

| Item | Value |
|---|---|
| Pin | O0 (push-pull data line) |
| Cell period | 12 chip cycles = 200 ns at 60 MHz (exact) |
| Cells | 144 (24 bits × 6 cells) |
| Bit time | 6 cells = 1.2 µs (nominal 1.25 µs, −4 %) |
| High time | 0 = 2 cells (400 ns), 1 = 4 cells (800 ns), both exact |
| Payload | 24 bits GRB, MSB first: G `0x30`, R `0x0F`, B `0xA5` |
| Role | Controller transmitter only |

## Timing derivation

WS2812 timing has a 1.25 µs bit and exact 0.4 / 0.8 µs high times. The largest
common cell that is at least 12 chip cycles is 200 ns (12 cycles), which keeps
both high times exact but makes the bit 6 cells = 1.2 µs. The resulting low
times are 0.8 µs (bit 0) and 0.4 µs (bit 1), about 50 ns below nominal, inside
the commonly specified ±150 ns window. This is the quantisation recorded for
this case.

The reset/latch gap (≥ 50 µs) is omitted because it alone would exceed the
240-cell budget at this cell size; it is documented, not simulated. The LED's
internal sampling, colour order variants, daisy-chain and electrical levels are
out of scope. WS2812 also exists in the Score library
(`code/score/lib/ws2812.score`); this is a separate campaign vector.

## Decoder checks

- Exact 144-cell window and a single O0 signal.
- Every 6-cell bit has one high pulse of exactly 2 or 4 cells followed by low.
- 24 bits reassemble in GRB order to `0x30 0x0F 0xA5`.
- Negative control: cell 13 (inside the 4-cell high pulse of green bit 2)
  flipped, shortening the pulse and must make `decode` raise
  `AssertionError`.

## References

- [Worldsemi WS2812B datasheet](https://cdn-shop.adafruit.com/datasheets/WS2812B.pdf) —
  T0H/T1H/T0L/T1L and reset time.
- [Adafruit NeoPixel Überguide](https://learn.adafruit.com/adafruit-neopixel-uberguide) —
  practical tolerance and GRB ordering context.
- [Jane Street protocol emulator brief](https://blog.janestreet.com/protocol-emulator-asic-competition/) —
  campaign constraints.

Evidence class: timings calculated from the datasheet and checked by the
independent decoder in software only. No RTL, gate-level or hardware run is
claimed here.
