# Stretched Shift

Stretched Shift is an original two-wire, conservatively timed shift interface with clock stretching. A master provides a clock and data, and a peripheral that needs more time holds the clock low while raising a separate stretch indicator. This is useful when a sensor cannot meet the nominal bit period but the board still wants a simple, slow, robust link.

## Wire contract

- O0 is the clock, O1 the data, O2 the active-high stretch indicator. Each cell is 100 chip cycles (about 1.67 us at 60 MHz), two orders of magnitude slower than the fastest campaign cases.
- Three idle cells with clock and data high. For each of eight bits (MSB first), the clock goes low for one cell with the data bit stable, then high for one cell. After the fourth data bit the clock stays low for three extra cells with O2 high; data must not move. Two idle cells close the frame.
- Payload is `96`. There is no addressing, acknowledgement or variable length.

## Bounded trace and limits

The decoder samples data on rising clock edges, requires exactly eight edges, checks the byte, then measures low-run lengths to find the single 4-cell stretched phase and confirms the stretch indicator is asserted only there. Its negative control changes a data bit before a sampling edge.

The trace shows one fixed stretch duration and one direction of flow (host to peripheral). It does not model a peripheral that can stretch for an arbitrary number of cycles, a timeout, a second master, or metastability at asynchronous clock boundaries. Timing margin is stated by the 100-cycle cell, not measured against a specific receiver.
