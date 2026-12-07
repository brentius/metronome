# Phase Lock Preamble

Phase Lock Preamble is an original single-wire NRZ frame built around receiver synchronization. A long alternating training run gives a receiver a guaranteed edge per bit from any starting phase; a fixed sync nibble confirms the boundary; and a deliberate run of three ones in the middle lets a receiver test that its bit counter still aligns after a burst of data.

## Wire contract

- O0 carries non-return-to-zero bits, one cell per bit, 12 chip cycles per cell (200 ns at 60 MHz).
- Two `0` cells are idle. Eight training cells alternate `1,0,...,0`. A 4-bit sync `1101` (`D`) follows. Then an 8-bit payload, MSB first, a 3-cell `111` resync marker, a 4-bit second field, and two `0` idle cells.
- Payload is `A6`; the second field is `3` (`0011`). There is no CRC, acknowledgement, variable payload length or target response.

## Bounded trace and limits

The decoder re-derives the boundary by scanning the alternating run from the first high cell rather than assuming the payload offset. It then reads the sync nibble, payload, resync marker and second field, checking the idle envelope. Its negative control breaks the alternation inside the training run.

This demonstrates a fixed-length framing aid and a mid-frame alignment check on a replayed trace. Adaptive phase-locked loops, jitter tolerance, false-sync rejection in open-ended traffic and resynchronization after an arbitrary bit slip are not modeled.
