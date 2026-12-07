# SD native CMD0 command frame

## Source

- SD Association, *SD Specifications, Part 1: Physical Layer Simplified Specification* (download index): <https://www.sdcard.org/downloads/pls/>
- SD Association, *SD Simplified Specifications* overview: <https://www.sdcard.org/downloads/pls/simplified_specs/>

## Role and exact subset

Bounded SD native-mode command frame for `CMD0` (GO_IDLE_STATE): 48 bits
`0x40 00 00 00 00 95` on CMD, clocked by CLK at 400 kHz. The frame is start
`0`, transmission `1`, 6-bit command index 0, 32-bit zero argument, 7-bit CRC7
`0x4A`, and end bit `1`. No card response, initialization sequence, data
transfer or multi-block behavior is included.

## Pins

| Symbol bit | Pin | Signal | Role |
|---|---|---|---|
| 0 | O0 | CLK | serial clock, idles low |
| 1 | O1 | CMD | command line, idles high, host-driven |
| 2, 3 | O2, O3 | — | unused, driven 0 |

## Cells and timing

- 100 cells, `period = 75` chip cycles.
- Cell = 75 × 16.667 ns = 1.25 µs; CLK period = 2.5 µs = 400 kHz
  (the SD identification-phase clock).
- 48 bits × 2 cells = 96 frame cells; frame = 120 µs.
- Pre/post: 2 cells each, CLK=0 CMD=1.

## Framing

Each bit is `[CLK low, CMD setup; CLK high, CMD sampled]`. The byte sequence
is `0x40 0x00 0x00 0x00 0x00 0x95`:

| Field | Bits | Value |
|---|---|---|
| Start | 1 | `0` |
| Transmission | 1 | `1` |
| Command index | 6 | `0` (CMD0) |
| Argument | 32 | `0` |
| CRC7 | 7 | `0x4A` |
| End | 1 | `1` |

CRC7 uses polynomial `0x09` (`x^7 + x^3 + 1`), init 0, MSB first; the last
byte is `(CRC7 << 1) | 1 = 0x95`.

## Decoder contract

`decode(words)` takes exactly 100 cell-aligned 4-bit GPIO words and checks idle
CMD high, 48 low/high CLK pairs, start/transmission bits, CMD0 index, zero
argument, CRC7 and the end bit. It imports no encoder or model.

`NEGATIVE_CONTROL = (7, 0b0010)` flips CMD on the sampled high cell of command
index bit 5, so the index/CRC checks raise `AssertionError`.

## Electrical and scope limits

Logic-level replay only. No open-drain CMD behavior, card detection, supply
ramp, response timing, initialization state machine, data lines or full SD
endpoint is claimed.

## Protocol-specific contribution

Adds a storage-card command frame with a fixed 48-bit layout, CRC7, a defined
400 kHz identification clock and an explicit end bit, distinct from the
campaign's other serial control frames.

## Evidence class

Timings are calculated from the cited published material at the nominal 60 MHz
campaign clock and checked by the independent software decoder in this folder.
No RTL, gate-level, SDF or hardware run is claimed here; the parent campaign
owns runner integration and measured evidence.
