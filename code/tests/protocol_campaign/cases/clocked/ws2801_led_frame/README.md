# WS2801 two-pixel LED frame

## Source

- World Semi, *WS2801 3-Channel Constant Current LED Driver with Programmable PWM Outputs*, preliminary datasheet: <https://cdn-shop.adafruit.com/datasheets/WS2801.pdf> (gray-scale data format, 24 clocks per pixel, rising-edge sample)
- World Semi WS2801 application note (frame-start bit and 24-bit channel order): <https://www.normandled.com/upload/201603/WS2801%20Datasheet.pdf>

## Role and exact subset

Bounded 2-wire LED data replay for two WS2801 pixels: 48 bits total, MSB
first, 24 bits per pixel in R, G, B order. Pixel 1 is `R=0x12 G=0x34 B=0x56`;
pixel 2 is `R=0xAB G=0xCD B=0xEF`. The data is sampled on the CLK rising edge.
No internal latch timeout, PWM output, cascaded forwarding or LED endpoint is
modeled.

## Pins

| Symbol bit | Pin | Signal | Role |
|---|---|---|---|
| 0 | O0 | CLK | serial clock, idles low |
| 1 | O1 | DATA | serial data, MSB first |
| 2, 3 | O2, O3 | — | unused, driven 0 |

## Cells and timing

- 100 cells, `period = 12` chip cycles.
- Cell = 200 ns; CLK period = 400 ns = 2.5 MHz (device maximum 25 MHz).
- 48 bits × 2 cells = 96 frame cells; frame = 19.2 µs.
- Pre/post: 2 idle cells each, CLK=0 DATA=0.

## Framing

Every bit is `[CLK low, DATA setup; CLK high, DATA sampled]`. The 48 bits are
grouped as 2 pixels × 3 channels × 8 bits, each pixel in R, G, B order, each
channel MSB first, matching the datasheet's "first bit is R MSB, last is B LSB"
description.

## Decoder contract

`decode(words)` takes exactly 100 cell-aligned 4-bit GPIO words and checks idle
levels, 48 low/high CLK pairs, and both RGB pixels. It imports no encoder or
model.

`NEGATIVE_CONTROL = (3, 0b0010)` flips DATA on the first R-channel MSB sample,
so the pixel check raises `AssertionError`.

## Electrical and scope limits

Logic-level data replay only. No constant-current output, PWM dimming, 500 µs
reset/latch timeout, cascaded clock/data regeneration, drive strength or
optical output claim.

## Protocol-specific contribution

Adds a two-wire, clocked, multi-device LED data stream with a 24-bit color word
and a long shift chain, distinct from address-based buses and from
self-clocked LED formats.

## Evidence class

Timings are calculated from the cited published material at the nominal 60 MHz
campaign clock and checked by the independent software decoder in this folder.
No RTL, gate-level, SDF or hardware run is claimed here; the parent campaign
owns runner integration and measured evidence.
