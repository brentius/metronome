# Quadrature Phase

Quadrature Phase is an original two-wire phase-rotation link. Rather than treating O0/O1 as data and clock, it transmits one symbol per beat by advancing a Gray-coded phase state clockwise or counter-clockwise. The receiver only has to observe which way the pair rotates, which is useful where one edge detector per lane already exists, for example a knob-style or motor-commutation harness reused as a data link.

## Wire contract

- O0/O1 carry a two-bit phase state. Legal states in clockwise order are `00`, `01`, `11`, `10`; each legal transition changes exactly one lane.
- Every cell is 12 chip cycles (200 ns at 60 MHz). Two `00` beats are idle. The next three transitions must be clockwise and act as a phase-lock marker. Eight data transitions follow: clockwise means bit `1`, counter-clockwise means bit `0`, MSB first. One hold beat repeats the final state.
- Payload is the single byte `A5`. There is no length field, CRC, target response or error recovery.

## Bounded trace and limits

The decoder recovers the bit sequence from transition direction, not from a stored expected cell array. It rejects diagonal transitions (both lanes changing at once), an incomplete marker and a missing final hold. Its negative control corrupts one data-phase cell.

This is a precomposed waveform. Clock recovery from arbitrary arrival times, lane-skew tolerance and a live bidirectional endpoint are out of scope; the phase-lock marker is a fixed, not adaptive, synchronizer.
