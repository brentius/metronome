# Triad Route

Triad Route is an original virtual-channel link for combining small count reports from two sources. It uses three binary lane combinations as trits and reserves the fourth combination to frame a packet.

O0 and O1 encode trits as binary values 0, 1, and 2. O2 clocks each symbol using one low setup cell and one high sample cell. Each cell is 12 chip cycles, or 200 ns at 60 MHz. `11` on O1:O0 marks idle and, when clocked, the start and end of the packet. Four trits form each record between those delimiters. The first selects channel 0 or 1, the next two carry a base-three value high trit first, and the last makes the sum divisible by three. The test interleaves `(0, 7)`, `(1, 1)`, `(0, 4)`. The decoder checks setup and sample states, packet boundaries, virtual-channel order, and the word checksum. The negative vector removes a sample edge.

The example replays a fixed push-pull packet and demultiplexes the result in the checker. Dynamic scheduling and error recovery are outside this trace.
