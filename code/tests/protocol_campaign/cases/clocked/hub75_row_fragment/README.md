# HUB75 single-lane row fragment

## Source

- Waveshare, [HUB75 LED matrix control sequence](https://docs.waveshare.com/LED) for shift, blank, latch, and display timing.
- HUB75 is a de facto LED-panel interface, not a formally standardized bus. Technical description and signal roles: <https://www.moonbaseotago.com/hub75/>
- ESPHome HUB75 panel component (signal map and blanking rules): <https://esphome.io/components/display/hub75/>
- ICN2037-class driver behavior (rising-edge shift, active-high latch, active-low OE): <https://github.com/ironsheep/P2-HUB75-LED-Matrix-Driver/blob/v4.1.0/DOCs/ICN2037/README.md>

## Role and exact subset

A four-signal row fragment: CLK, LAT, OE_N and the single data lane R1. Eight
pixel bits `0xA5` are shifted on R1, latched while the panel is blanked, then
OE_N is enabled for one cell. The other five RGB lanes and the A-E row address
are outside the fragment because only four campaign symbols are available. This
is not a full panel scan, BCM brightness controller or display endpoint.

## Pins

| Symbol bit | Pin | Signal | Role |
|---|---|---|---|
| 0 | O0 | CLK | shift clock, idles low |
| 1 | O1 | LAT | active-high latch |
| 2 | O2 | OE_N | active-low output enable, high = blank |
| 3 | O3 | R1 | upper-half red data lane |

## Cells and timing

- 24 cells, `period = 14` chip cycles.
- Cell = 233.3 ns; CLK period = 466.7 ns = 2.143 MHz.
- 8 shift clocks (16 cells), 2 latch cells, 2 enable cells, 4 idle cells.
- Pre/post: blanked, CLK=0 LAT=0 OE_N=1 R1=0.

## Framing

For each column, R1 changes while CLK is low and is sampled on the rising edge;
LAT stays low and OE_N stays high during shifting. After the eighth rising
edge, LAT pulses high for one cell with CLK low and OE_N still high, then
returns low. OE_N goes low for one cell with CLK and LAT low, then returns high.
The decoder also enforces that CLK and LAT are never active while OE_N is low.

## Decoder contract

`decode(words)` takes exactly 24 cell-aligned 4-bit GPIO words and checks the
blank pre/post states, eight shift pairs, the row byte, the latch pulse, the
one-cell enable, and the blanking invariants. It imports no encoder or model.

`NEGATIVE_CONTROL = (5, 0b1000)` flips R1 on the sampled high cell of pixel bit
1, so the row-byte check raises `AssertionError`.

## Electrical and scope limits

One data lane at logic level only. No panel driver IC, 5 V level shifting,
current sink, row address, RGB color, BCM timing, refresh rate or full HUB75
connector is modeled. HUB75 timing is panel-dependent; the fragment follows the
common rising-edge/latch/blank convention and makes no panel-specific timing
signoff claim.

## Protocol-specific contribution

Adds a parallel-display shift/latch/enable structure with an explicit blanking
invariant and a lane-count-constrained subset, complementing the serial LED and
shift-register cases.

## Evidence class

Timings are calculated from the cited published material at the nominal 60 MHz
campaign clock and checked by the independent software decoder in this folder.
No RTL, gate-level, SDF or hardware run is claimed here; the parent campaign
owns runner integration and measured evidence.
