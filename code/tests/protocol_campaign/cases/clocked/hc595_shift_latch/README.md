# 74HC595 shift-and-latch

## Source

- Nexperia, *74HC595 / 74HCT595 8-bit serial-in, serial or parallel-out shift register with output latches*: <https://assets.nexperia.com/documents/data-sheet/74HC_HCT595.pdf>
- Texas Instruments, *SN74HC595* datasheet (equivalent timing and pin behavior): <https://www.ti.com/lit/ds/symlink/sn74hc595.pdf>

## Role and exact subset

Bounded single-package replay: 16 bits `0xC3A5` are shifted MSB first into two
cascaded 8-bit stages of one logical chain, then RCLK latches them and OE_N is
asserted for one cell. The fragment represents one package's shift/latch
sequencing; it does not model a second physical package, output loads or a
3-state bus.

## Pins

| Symbol bit | Pin | Signal | Role |
|---|---|---|---|
| 0 | O0 | SER | serial data in, MSB first |
| 1 | O1 | SRCLK | shift clock, idles low, rising-edge shift |
| 2 | O2 | RCLK | storage-register latch clock, idles low |
| 3 | O3 | OE_N | active-low output enable, high = disabled |

## Cells and timing

- 40 cells, `period = 12` chip cycles.
- Cell = 200 ns; SRCLK period = 400 ns = 2.5 MHz.
- 16 bits × 2 cells = 32 shift cells; 2 latch, 2 enable, 4 idle cells.
- Pre/post: 2 cells each, SER=0 SRCLK=0 RCLK=0 OE_N=1.

## Framing

Each bit is `[SRCLK low with SER setup, SRCLK high with SER sampled]`. RCLK is
low and OE_N is high throughout shifting. After the sixteenth rising edge,
RCLK pulses high for one cell with SRCLK low, then returns low. OE_N goes low
for one cell with both clocks low, then returns high.

## Decoder contract

`decode(words)` takes exactly 40 cell-aligned 4-bit GPIO words and checks the
disabled idle state, 16 shift pairs, the 16-bit payload, the latch pulse after
exactly 16 clocks, and OE_N enabling only after the latch. It imports no encoder
or model.

`NEGATIVE_CONTROL = (7, 0b0001)` flips SER on the sampled high cell of bit 2, so
the payload check raises `AssertionError`.

## Electrical and scope limits

Logic-level replay only. No output current, propagation delay, cascaded package
count, load capacitance or 3-state contention is modeled or claimed.

## Protocol-specific contribution

Adds a shift-register component protocol with separate shift and storage
clocks, an output-enable interlock and a strict ordering constraint, distinct
from byte-oriented serial buses.

## Evidence class

Timings are calculated from the cited published material at the nominal 60 MHz
campaign clock and checked by the independent software decoder in this folder.
No RTL, gate-level, SDF or hardware run is claimed here; the parent campaign
owns runner integration and measured evidence.
