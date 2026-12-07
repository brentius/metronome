# MIPI RFFE register-write command sequence

## Source

- MIPI Alliance, *RF Front-End Control Interface (RFFE)*: <https://www.mipi.org/specifications/rf-front-end>
- MIPI Alliance, *Specification for RF Front-End Control Interface*, v1.10 (SSC, frame definitions, odd parity, bus park): <https://e2e.ti.com/cfs-file/__key/communityserver-discussions-components-files/390/mipi_5F00_RFFE_5F00_Specification_5F00_v1_2D00_10.pdf>

## Role and exact subset

Bounded register-write command sequence: SSC (SDATA high then low with SCLK
low), a 13-bit command frame with slave address `0x3` and register-write
command for address `0x1A`, a 9-bit data frame `0x5A`, odd parity on each frame,
and one bus-park clock with SDATA held low. Read turnaround, triggers, VIO
levels and the RF endpoint are out of scope.

## Pins

| Symbol bit | Pin | Signal | Role |
|---|---|---|---|
| 0 | O0 | SCLK | serial clock, idles low |
| 1 | O1 | SDATA | bidirectional data pin, master-driven here |
| 2, 3 | O2, O3 | — | unused, driven 0 |

## Cells and timing

- 52 cells, `period = 20` chip cycles.
- Cell = 333.3 ns; SCLK period = 666.7 ns = 1.5 MHz (RFFE allows up to 26 MHz).
- SSC uses two cells with SCLK low. The frames use 22 clocks and bus park uses one clock.
- Pre/post: 2 idle cells each, SCLK=0 SDATA=0.

## Framing

The SSC occupies two SCLK-low cells with SDATA `1` then `0`. Each frame bit is
`[SCLK low with SDATA setup, SCLK high with SDATA sampled]`.

| Field | Bits | Value |
|---|---|---|
| Slave address | 4 | `0011` (`0x3`) |
| Command | 8 | `010 11010` (register write, address `0x1A`) |
| Command parity | 1 | odd over the 12 preceding bits |
| Data | 8 | `0x5A` |
| Data parity | 1 | odd over the 8 data bits |

The bus-park cycle is one SCLK period with SDATA driven low. The fragment uses
push-pull logic levels; the real bus park is a release/pull-down condition.

## Decoder contract

`decode(words)` takes exactly 52 cell-aligned 4-bit GPIO words and checks idle
levels, the SSC, 22 clock pairs, odd parity on both frames, the register-write
command prefix and address, the data byte, and the bus-park cycle. It imports no
encoder or model.

`NEGATIVE_CONTROL = (31, 0b0010)` flips SDATA at the first data-frame sample.
The decoder rejects the change within that SCLK period.

## Electrical and scope limits

Logic-level replay only. No 1.2 V/1.8 V VIO levels, hysteresis, read
turnaround, slave response, trigger timing, multi-master arbitration or RF
front-end behavior is claimed. The bus-park release is represented as a driven
low, not as a measured high-Z/pull-down state.

## Protocol-specific contribution

Adds a two-wire control bus with a sequence-start condition, per-frame odd
parity and a bus-park cycle, clearly distinct from I2C's START/ACK framing.

## Evidence class

Timings are calculated from the cited published material at the nominal 60 MHz
campaign clock and checked by the independent software decoder in this folder.
No RTL, gate-level, SDF or hardware run is claimed here; the parent campaign
owns runner integration and measured evidence.
