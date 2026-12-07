# Gray Telemetry

Gray Telemetry is an original three-lane state-reporting protocol. A source publishes a small counter or state value already Gray-coded, so that consecutive samples differ in exactly one lane. That property lets a receiver reject an impossible jump and makes each lane change individually observable even when lanes arrive with different delays. It fits status reporting from a remote node where a full packet is overkill.

## Wire contract

- O0..O2 carry the three-bit Gray code. O3 is the active-high VALID strobe. Each cell is 12 chip cycles (200 ns at 60 MHz).
- Two `0` cells are idle. Each sample is two cells: a valid cell with O3 `1` and the Gray code, then a hold cell with O3 `0` and the same code. Eight samples follow, then two `0` idle cells.
- Values `0,1,2,3,4,5,4,3` map to Gray codes `000,001,011,010,110,111,110,010`. There is no address, checksum, acknowledgement or variable sample count.

## Bounded trace and limits

The decoder requires the strobe/hold pair, stable data between the pair, exactly one lane change between consecutive samples, and the exact decoded sequence after Gray-to-binary conversion. Its negative control flips a data lane on a valid cell so the code no longer matches its hold cell.

The trace is a fixed replay, not a live encoder with metastability handling. It does not handle a skipped sample, a lane that glitches between samples, or a value that legitimately jumps by more than one step (the protocol forbids that by construction). Gray coding here detects, but does not correct, a multi-lane upset.
