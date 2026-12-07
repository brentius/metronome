# Credit Pulse

Credit Pulse is an original open-drain exchange for a producer that must request buffer space. Two independent lines let the receiver reply without switching the direction of the request line.

O0 is request, O1 is credit, and both are idle high through pull-ups. A cell lasts 48 cycles, or 800 ns at 60 MHz. After two idle cells, the producer sends an MSB-first two-bit request as two active-low pulses. One cell means zero and two cells mean one. A single idle cell separates the request pulses. After two idle turnaround cells, the responder pulls credit low for one cell to deny or two cells to grant. This vector requests `10` twice. A denial is followed by three idle cells and a grant is followed by two idle cells. The decoder checks widths, sequencing, and exclusive low ownership. The negative vector overlaps request with the first credit response.

One programmable image drives both sides of this fixed exchange, and the bench models digital pull-ups. Credit decisions, contention between devices, backoff scheduling, and electrical timing are outside this trace.
