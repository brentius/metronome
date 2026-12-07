# Weave Strobe

Weave Strobe is an original short sensor link with one transition per data bit and a separate frame gate. A receiver can derive its bit events from the XOR of the data and strobe lanes while the frame gate is high.

O0 carries data, O1 carries strobe, and O2 enables the frame. Each cell is 24 chip cycles, or 400 ns at 60 MHz. After two all-low idle cells, the gate rises for one lead cell. In each of the next 13 cells, O0 changes to encode a changed bit, and O1 toggles when the bit stays the same. The fields are a four-bit address `9`, an eight-bit sample `B6`, and one even parity bit, in MSB-first order. The gate drops for two cells while the lanes retain their last values. The decoder checks that exactly one data or strobe lane changes per active bit and that the fields and parity match. Its negative control forces two lane transitions at the first bit.

The image replays one push-pull GPIO frame. Receiver synchronization, variable arrival times, and analog link behavior are outside this trace.
