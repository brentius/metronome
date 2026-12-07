# Token Ring Slot

Token Ring Slot is an original three-node, four-wire exchange on a fixed schedule. A two-bit node field identifies which node owns the shared line, a slot bit marks the token window, and O0 carries that node's status nibble. The token passes `1 -> 2 -> 3`, then the bus idles. It models a deterministic round-robin sensor ring where only the token holder may drive.

## Wire contract

- O0 is the shared open-drain data line (`od_mask = 0b0001`). O1/O2 carry the 2-bit node id `1`, `2`, `3`. O3 is the slot/token marker.
- Each cell is 12 chip cycles (200 ns at 60 MHz). After two idle cells, each node sends: two token cells (`slot=1`, node id, data high), a start cell (data `0`), four MSB-first nibble bits, one even parity bit, one stop cell (data high), then two idle cells (`node=0`, `slot=0`).
- Node statuses are `5`, `A`, `3`; three slots, 35 cells total. There is no arbitration, token loss detection or variable ring size.

## Bounded trace and limits

The decoder checks that the token appears in strict `1,2,3` order, that each data bit lies inside its own slot and node field, that idle cells clear both fields, and that each nibble's parity is even. Its negative control flips one bit of the second token's node id, so the ring order becomes `1,3,3`.

The trace replays a fixed schedule with one owner at a time. It does not demonstrate electrical contention, token recovery after a missing node, priority, or a node that declines its slot. The open-drain release is represented by the pin mask and resolved levels, not by a live multi-driver simulation.
