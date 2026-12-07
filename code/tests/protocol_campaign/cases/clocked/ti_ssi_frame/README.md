# TI synchronous serial (SSI) frame

## Source

- Texas Instruments, *Stellaris LM3S1918 Microcontroller Data Sheet*, §13.3.3 "TI Synchronous Serial Frame Format": <https://www.ti.com/lit/ds/symlink/lm3s1918.pdf>
- Texas Instruments SSI register description (SPH/SPO and frame formats): <https://software-dl.ti.com/simplelink/esd/simplelink_cc13xx_cc26xx_sdk/6.10.00.29/exports/docs/driverlib_cc13xx_cc26xx/cc13x2_cc26x2/register_descriptions/CPU_MMAP/SSI0.html>

## Role and exact subset

Bounded host-to-target TI SSI frame: a one-SCLK-period FS pulse, then 16-bit
MSB-first word `0xB4C1` on SIMO. SCLK and FS idle low. Data is launched on the
rising edge and sampled on the falling edge. SOMI is released through the Case
`od_mask` and reads as a pulled-up high; no target response is generated.

## Pins

| Symbol bit | Pin | Signal | Role |
|---|---|---|---|
| 0 | O0 | SCLK | serial clock, idles low |
| 1 | O1 | FS | frame sync, high for one SCLK period |
| 2 | O2 | SIMO | host data out, MSB first |
| 3 | O3 | SOMI | released (`od_mask = 0b1000`), reads pulled-up high |

## Cells and timing

- 38 cells, `period = 14` chip cycles.
- Cell = 233.3 ns; SCLK period = 466.7 ns = 2.143 MHz.
- FS pulse = 1 clock (2 cells), data = 16 clocks (32 cells).
- Pre/post: 2 cells each, SCLK=0 FS=0 SOMI=1.

## Framing

Cell order is `[SCLK high, SCLK low]` per bit. The FS pulse occupies the first
high/low pair with FS=1 on the high cell only; the first data MSB is launched
on the next rising edge. Every data bit is present on the high cell and is
sampled on the following low cell. SOMI stays released for the whole capture.

## Decoder contract

`decode(words)` takes exactly 38 cell-aligned 4-bit GPIO words and checks idle
levels, the one-clock FS pulse, 16 launch-high/sample-low pairs, the 16-bit
payload, and SOMI high on every cell. It imports no encoder or model.

`NEGATIVE_CONTROL = (7, 0b0100)` flips SIMO on the sampled low cell of bit 1,
so the payload check raises `AssertionError`.

## Electrical and scope limits

Logic-level replay only. The release is encoded by the Case od_mask; the
resolved capture merely reads high. No target, FIFO, full-duplex receive path,
drive strength or setup/hold signoff is claimed.

## Protocol-specific contribution

Adds a frame-sync pulse plus launch-on-rising/sample-on-falling phase, a
released target-input lane, and framing distinct from the campaign's generic SPI
modes.

## Evidence class

Timings are calculated from the cited published material at the nominal 60 MHz
campaign clock and checked by the independent software decoder in this folder.
No RTL, gate-level, SDF or hardware run is claimed here; the parent campaign
owns runner integration and measured evidence.
