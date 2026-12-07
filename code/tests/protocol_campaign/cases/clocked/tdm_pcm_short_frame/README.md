# TDM / PCM short-frame sync

## Source

- Texas Instruments, *Audio Serial Interface Configurations for Audio Codecs* (SLAA590), TDM and DSP/short-frame modes: <https://www.ti.com/lit/an/slaa590/slaa590.pdf>
- Texas Instruments, *TMS320C6000 DSP Multichannel Audio Serial Port (McASP) Reference Guide* (multi-slot TDM framing): <https://www.ti.com/lit/ug/spru041j/spru041j.pdf>

## Role and exact subset

Bounded logic-level replay of one short-frame-sync TDM frame with four 8-bit
slots (`0x3C 0x5A 0xC3 0x96`). FS is high for exactly one BCLK period at the
start of slot 0. This is the short-frame (one-bit) variant, not long-frame sync,
not a multi-lane TDM fabric and not an audio endpoint.

## Pins

| Symbol bit | Pin | Signal | Role |
|---|---|---|---|
| 0 | O0 | BCLK | bit clock, idles low, rising-edge sample |
| 1 | O1 | FS | frame sync, one BCLK wide at slot 0 |
| 2 | O2 | DATA | serial data, transmitter driven |
| 3 | O3 | — | unused, driven 0 |

## Cells and timing

- 68 cells, `period = 16` chip cycles.
- Cell = 16 × 16.667 ns = 266.7 ns; BCLK period = 533.3 ns = 1.875 MHz.
- 32 data bits × 2 cells = 64 frame cells; frame = 17.07 µs.
- Pre/post: 2 cells each, BCLK=0 FS=0 DATA=0.

## Framing

Each bit is `[BCLK low, BCLK high]`; DATA is sampled on the rising edge. FS is
high in both cells of bit 0 only. Slots are fixed at 8 bits: slot 0 `0x3C`,
slot 1 `0x5A`, slot 2 `0xC3`, slot 3 `0x96`, all MSB first.

## Decoder contract

`decode(words)` takes exactly 68 cell-aligned 4-bit GPIO words and checks idle
levels, 32 BCLK pairs, FS width/position, and the four slot values. It imports
no encoder or model.

`NEGATIVE_CONTROL = (3, 0b0100)` flips DATA at the first slot-0 MSB sample, so
the slot payload check raises `AssertionError`.

## Electrical and scope limits

Logic-level only. No audio conversion, channel mapping beyond four fixed slots,
clock recovery, drive strength or full TDM endpoint.

## Protocol-specific contribution

Exercises a multi-slot frame sync that is one bit wide, distinct from I2S's
50 % WS and from SPI-style chip selects, with a four-slot payload boundary.

## Evidence class

Timings are calculated from the cited published material at the nominal 60 MHz
campaign clock and checked by the independent software decoder in this folder.
No RTL, gate-level, SDF or hardware run is claimed here; the parent campaign
owns runner integration and measured evidence.
