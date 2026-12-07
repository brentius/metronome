# 93C46 Microwire WRITE frame

## Source

- STMicroelectronics, *M93C46 1-Kbit Microwire serial access EEPROM*: <https://www.st.com/resource/en/datasheet/m93c46-w.pdf> (Table 4/5 instruction set; §5.2.2 WRITE)
- Fairchild / onsemi FM93C46 datasheet, Microwire timing: <https://www.farnell.com/datasheets/7431.pdf>

## Role and exact subset

Bounded host-to-EEPROM x16 WRITE frame for a 93C46: start bit `1`, opcode
`01`, 6-bit address `0x2A`, 16-bit data `0xA55A`, for 25 SK rising edges. CS
stays high for the whole frame and returns low before the next rising edge, as
required for the self-timed write. DO is released through the Case `od_mask` and
reads as a pulled-up high. No write-enable, erase, ready/busy polling or read
response is included.

## Pins

| Symbol bit | Pin | Signal | Role |
|---|---|---|---|
| 0 | O0 | CS | chip select, high for the frame |
| 1 | O1 | SK | serial clock, idles low |
| 2 | O2 | DI | host data in, MSB first |
| 3 | O3 | DO | released (`od_mask = 0b1000`), reads pulled-up high |

## Cells and timing

- 54 cells, `period = 30` chip cycles.
- Cell = 500 ns; SK period = 1 µs = 1 MHz, within the 93C46 2 MHz limit.
- 25 bits × 2 cells = 50 frame cells; frame = 25 µs.
- Pre/post: 2 cells each with CS=0 SK=0 DI=0 DO=1.

## Framing

Each bit is `[SK low with DI setup, SK high with DI sampled]`. The bit sequence
is:

| Field | Bits | Value |
|---|---|---|
| Start | 1 | `1` |
| Opcode | 2 | `01` (WRITE) |
| Address | 6 | `101010` (`0x2A`) |
| Data | 16 | `1010 0101 0101 1010` (`0xA55A`) |

Total 25 clocks, matching the x16 WRITE entry in the datasheet.

## Decoder contract

`decode(words)` takes exactly 54 cell-aligned 4-bit GPIO words and checks CS
high for every frame cell, 25 SK setup/rising pairs, the start bit, WRITE
opcode, address, data, and DO high. It imports no encoder or model.

`NEGATIVE_CONTROL = (23, 0b0100)` flips DI on the sampled high cell of data bit
1, so the data check raises `AssertionError`.

## Electrical and scope limits

Logic-level replay only. The released DO is represented by the Case od_mask and
a resolved high; no EEPROM cell, programming time, ready/busy behavior, drive
strength or full memory endpoint is claimed.

## Protocol-specific contribution

Adds a memory-command frame with start/opcode/address/data fields, a
clock-sampled input lane, and an explicitly released output lane, distinct from
SPI-style chip-select framing.

## Evidence class

Timings are calculated from the cited published material at the nominal 60 MHz
campaign clock and checked by the independent software decoder in this folder.
No RTL, gate-level, SDF or hardware run is claimed here; the parent campaign
owns runner integration and measured evidence.
