# SSI absolute encoder frame

## Source

- SICK, *SSI Interface Description* (technical information 8027422): <https://www.sick.com/media/docs/9/79/079/technical_information_ssi_interface_description_en_im0100079.pdf>
- Analog Devices, *AN-2614: SSI Absolute Encoder Protocol Support for TMC8100*: <https://www.analog.com/en/resources/app-notes/an-2614.html>

## Role and exact subset

Bounded SSI absolute-encoder response: both CLK and DATA idle high; the first
falling edge latches the encoder value; a 25-bit frame (one `0` start bit plus
24 position bits `0x00A5C3`) is launched on rising edges and sampled on falling
edges; an extra rising edge drives the end-of-transmission `0` marker.
Differential line drivers, parity, Gray decoding and pause-time behavior are
not modeled.

## Pins

| Symbol bit | Pin | Signal | Role |
|---|---|---|---|
| 0 | O0 | CLK | master clock, idles high |
| 1 | O1 | DATA | encoder data, idles high |
| 2, 3 | O2, O3 | — | unused, driven 0 |

## Cells and timing

- 56 cells, `period = 16` chip cycles.
- Cell = 266.7 ns; CLK period = 533.3 ns = 1.875 MHz (within the usual 2 MHz SSI limit).
- 26 clock cycles: 25 data bits plus the end-marker clock; frame = 13.87 µs.
- Pre: 2 cells CLK=1 DATA=1. Post: CLK=1 DATA=0 (pause), then CLK=1 DATA=1 (idle).

## Framing

Each cycle is `[CLK low, CLK high]`. DATA is launched on the rising edge and is
held through the next falling-edge sample, so the high cell of cycle k and the
low cell of cycle k+1 must agree. The launched sequence is:

| Field | Bits | Value |
|---|---|---|
| Start | 1 | `0` |
| Position | 24 | `0x00A5C3` |
| End marker | 1 | `0` |

## Decoder contract

`decode(words)` takes exactly 56 cell-aligned 4-bit GPIO words and checks the
idle-high pre/post levels, 26 low/high clock pairs, launch-to-sample hold, the
start bit, position and end marker. It imports no encoder or model.

`NEGATIVE_CONTROL = (5, 0b0010)` flips DATA on the launch cell of position bit
23, so the position check raises `AssertionError`.

## Electrical and scope limits

Logic-level replay only. No differential RS-422/RS-485 signaling, line
termination, monoflop/pause timing, parity, Gray-code interpretation of a real
mechanical position, or full encoder endpoint.

## Protocol-specific contribution

Adds an idle-high clock/data protocol with launch-on-rising, sample-on-falling
hold requirements and an explicit end-of-frame marker; it is distinct from the
TI SSI frame despite the shared "SSI" acronym.

## Evidence class

Timings are calculated from the cited published material at the nominal 60 MHz
campaign clock and checked by the independent software decoder in this folder.
No RTL, gate-level, SDF or hardware run is claimed here; the parent campaign
owns runner integration and measured evidence.
