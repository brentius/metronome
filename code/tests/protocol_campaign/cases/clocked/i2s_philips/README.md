# I2S Philips stereo frame

## Source

- NXP, [I²S bus specification UM11732, Rev. 3.0](https://www.nxp.com/docs/en/user-manual/UM11732.pdf), based on the Philips specification.
- Texas Instruments, *Audio Serial Interface Configurations for Audio Codecs* (SLAA590): <https://www.ti.com/lit/an/slaa590/slaa590.pdf>

## Role and exact subset

Bounded logic-level replay of one I2S Philips frame: 16-bit left word `0x1234`,
16-bit right word `0xABCD`, MSB first, with the characteristic one-BCLK
WS-to-MSB delay. A leading dummy bit carries the WS transition that precedes
the left MSB, so the delay is visible inside the capture. This is not an audio
codec, clock master, sample-rate converter or dynamic endpoint.

## Pins

| Symbol bit | Pin | Signal | Role in this fragment |
|---|---|---|---|
| 0 | O0 | BCLK | bit clock, idles low, rising-edge sample |
| 1 | O1 | WS | left/right select, changes one BCLK before the next MSB |
| 2 | O2 | SD | serial data, transmitter driven |
| 3 | O3 | — | unused, driven 0 |

## Cells and timing

- 70 cells, `period = 20` chip cycles.
- Cell = 20 × 16.667 ns = 333.3 ns (calculated at 60 MHz).
- BCLK period = 2 cells = 666.7 ns = 1.5 MHz.
- 33 BCLK periods (one dummy + 16 left + 16 right); full frame = 22.0 µs.
- Pre: 2 idle cells BCLK=0 WS=1 SD=0. Post: 2 cells BCLK=0 WS=0 SD=0.

## Framing

Pairs are `[BCLK low, BCLK high]`. SD and WS remain constant within each pair
and are sampled on the rising edge. WS falls during the dummy bit, one BCLK
before the left MSB. WS rises on the left LSB, one BCLK before the right MSB.
It falls again on the right LSB, marking where the next left word would begin
one BCLK later. The decoder checks these boundaries separately from the payloads.

## Decoder contract

`decode(words)` takes exactly 70 cell-aligned 4-bit GPIO words (bit 0 = O0,
bit 1 = O1, bit 2 = O2) and returns a JSON-serializable dict. It checks idle
levels, 33 low/high pairs, the WS shape, and both payload words. It imports no
encoder, program or chip model.

`NEGATIVE_CONTROL = (5, 0b0100)` flips SD at the left MSB sample. The decoder
rejects the change within that BCLK pair.

## Electrical and scope limits

Logic-level pin states only. No analog audio, codec, drive strength, clock
jitter, sample-rate accuracy or full-duplex endpoint is modeled or claimed.

## Protocol-specific contribution

Adds audio framing with a non-obvious clock/data phase, a one-bit early WS
transition, and a three-signal lane arrangement distinct from the campaign's
SPI/I2C/UART families.

## Evidence class

Timings are calculated from the cited published material at the nominal 60 MHz
campaign clock and checked by the independent software decoder in this folder.
No RTL, gate-level, SDF or hardware run is claimed here; the parent campaign
owns runner integration and measured evidence.
