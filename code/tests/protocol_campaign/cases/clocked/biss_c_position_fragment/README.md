# BiSS-C encoder response fragment

## Source

- iC-Haus, *BiSS C Protocol Description*, Rev D2: <https://biss-interface.com/wp-content/uploads/2024/07/BiSS_C_protocol_D2en.pdf>
- Renishaw, *BiSS C-mode (unidirectional) for EVOLUTE encoders*: <https://www.renishaw.com/resourcecentre/download/data-sheet-biss-c-mode-unidirectional-for-evolute-encoders--147010?userLanguage=en>
- iC-Haus, *BiSS AN3: CRC polynomials and calculation* (poly 0x43, inverted): <https://biss-interface.com/wp-content/uploads/2025/07/BiSS_AN3_appnote_E3en.pdf>

## Role and exact subset

Bounded point-to-point BiSS-C encoder response: one sync MA clock, Ack `0`,
Start `1`, the mandatory `0` bit, a 24-bit position `0x00A5C3`, error and
warning bits (both 0), and an inverted 6-bit CRC over the 26 data bits. The
campaign replays both the master clock and the encoder data as logic levels;
line delay, timeout and register communication are out of scope.

## Pins

| Symbol bit | Pin | Signal | Role |
|---|---|---|---|
| 0 | O0 | MA | master clock, idles high |
| 1 | O1 | SLO | encoder serial data, idles high |
| 2, 3 | O2, O3 | — | unused, driven 0 |

## Cells and timing

- 76 cells, `period = 12` chip cycles.
- Cell = 200 ns; MA period = 400 ns = 2.5 MHz (BiSS allows 80 kHz to 10 MHz).
- 36 MA cycles: 1 sync + Ack + Start + 0 + 24 position + error + warning + 6 CRC.
- Frame = 14.4 µs. Pre/post: 2 idle cells each, MA=1 SLO=1.

## Framing

Each clock is `[MA low, SLO bit; MA high, SLO bit]`; SLO is stable within a
period and is sampled on the MA rising edge. Cycle 0 holds SLO high for the sync
clock, cycle 1 drives Ack low, cycle 2 drives Start high, cycle 3 drives the
mandatory 0, cycles 4-27 carry the position MSB first, cycles 28-29 carry error
and warning, cycles 30-35 carry the inverted CRC-6 MSB first.

The CRC is CRC-6 with polynomial `0x43` (`x^6 + x + 1`), init 0, over the
position, error and warning bits, then inverted before transmission.

## Decoder contract

`decode(words)` takes exactly 76 cell-aligned 4-bit GPIO words and checks idle
levels, 36 MA low/high cycles, the sync/Ack/Start/0 sequence, the 24-bit
position, error/warning, and the CRC. It imports no encoder or model.

`NEGATIVE_CONTROL = (11, 0b0010)` flips SLO at the first position-bit sample;
the position and CRC checks raise `AssertionError`.

## Electrical and scope limits

Logic-level replay only. No RS-485 differential pair, line-delay compensation,
BiSS timeout, multi-slave bus, register access, or full encoder endpoint is
claimed. SLO is modeled with setup before the MA rising sample; sub-cell line
delay and the post-edge lag described by the specification are not represented.

## Protocol-specific contribution

Adds an industrial encoder frame with a header sequence, a non-trivial inverted
CRC-6, and an idle-high clock/data pair, distinct from the campaign's
synchronous serial and memory frames.

## Evidence class

Timings are calculated from the cited published material at the nominal 60 MHz
campaign clock and checked by the independent software decoder in this folder.
No RTL, gate-level, SDF or hardware run is claimed here; the parent campaign
owns runner integration and measured evidence.
