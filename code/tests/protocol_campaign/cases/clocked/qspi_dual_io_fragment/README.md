# QSPI 1-1-2 dual-output fragment

## Source

- Winbond, *W25Q32JV 3V 32M-bit Serial Flash Memory with Dual, Quad SPI*, Rev C, Figure 18 "Fast Read Dual Output (3Bh)": <https://www.winbond.com/resource-files/w25q32jv%20spi%20revc%2008302016.pdf>
- Winbond W25Q32JV current revision: <https://www.winbond.com/resource-files/W25Q32JV%20RevK%2004272026%20Plus.pdf>

## Role and exact subset

A truthful 1-1-2 fragment of QSPI dual-output read: instruction `0x3B` and a
24-bit address `0x001234` on IO0, eight dummy clocks, then four bytes
`DE AD BE EF` on IO0/IO1. A full quad transfer needs SCK, CS_N and four data
lanes (six signals); this campaign tile has four symbols, so keeping SCK and
CS_N leaves only two data lanes. Quad/nibble mode is therefore not claimed.

## Pins

| Symbol bit | Pin | Signal | Role |
|---|---|---|---|
| 0 | O0 | SCK | serial clock, mode 0, idles low |
| 1 | O1 | CS_N | active-low chip select |
| 2 | O2 | IO0 | instruction/address, then D6,D4,D2,D0 |
| 3 | O3 | IO1 | pulled-up 1-1 DO level, then D7,D5,D3,D1 |

## Cells and timing

- 116 cells, `period = 12` chip cycles.
- Cell = 200 ns; SCK period = 400 ns = 2.5 MHz.
- 40 single-lane bits (8 instruction + 24 address + 8 dummy) = 80 cells.
- 16 dual clocks × 2 bits = 32 data bits = 32 cells.
- Pre/post: 2 idle cells each, SCK=0 CS_N=1 IO0=1 IO1=1.

## Framing

Mode 0: CS_N falls before the first SCK rising edge; data is launched while SCK
is low and sampled on the rising edge. In the 1-1 phase IO0 carries the
instruction and address MSB first and IO1 is held at the pulled-up level of the
high-Z DO lane. In the dual phase each clock carries D7,D5,D3,D1 on IO1 and
D6,D4,D2,D0 on IO0, matching the datasheet's dual-output format note.

## Decoder contract

`decode(words)` takes exactly 116 cell-aligned 4-bit GPIO words, checks CS_N for
the whole transfer, 56 rising SCK edges, instruction/address, the pulled-up IO1
level in 1-1 mode, and the dual bytes. Dummy-bit values are protocol
don't-care and are not asserted. It imports no encoder or model.

`NEGATIVE_CONTROL = (83, 0b0100)` flips IO0 at the first dual-data sample, so
the payload check raises `AssertionError`.

## Electrical and scope limits

Logic-level fragment only. The pulled-up IO1 in 1-1 mode is represented as a
high level, not as a measured high-Z release. No flash device, dummy-cycle
timing signoff, quad mode, or full read transaction is claimed.

## Protocol-specific contribution

Adds a multi-lane data phase where two bits share one clock, an instruction /
address / dummy / data boundary, and a lane-count-constrained truthful subset
instead of an over-claimed quad frame.

## Evidence class

Timings are calculated from the cited published material at the nominal 60 MHz
campaign clock and checked by the independent software decoder in this folder.
No RTL, gate-level, SDF or hardware run is claimed here; the parent campaign
owns runner integration and measured evidence.
