# Width Code IR

Width Code IR is an original single-wire optical-envelope protocol. It encodes each bit in the duration of a mark burst and uses a fixed short space between marks, as consumer infrared remotes do. A host can generate it by toggling one GPIO and gating a carrier elsewhere; a receiver measures high-run lengths.

## Wire contract

- O0 is the active-high mark envelope. Each cell is 12 chip cycles (200 ns at 60 MHz); a mark is a run of `1` cells and a space is a run of `0` cells.
- Two `0` cells are idle. A 4-cell mark followed by a 2-cell space is the sync header. Then eight data bits follow, MSB first: bit `0` is a 1-cell mark, bit `1` is a 2-cell mark, and every mark is followed by a 1-cell space except the last, whose space is extended to at least 3 cells as an end gap.
- Payload is `6C`. There is no address, checksum, repeat code or carrier-modulation model.

## Bounded trace and limits

The decoder forms runs, checks the idle/sync envelope, maps mark widths to bits and enforces the short/long gap rules. Its negative control stretches the leading idle by turning one sync-mark cell low, which breaks the idle run.

The trace assumes an ideal envelope detector and exact cell timing. Carrier frequency, duty cycle, ambient light, tolerance to ±25 % width drift and dynamic repeat frames are not modeled. It also does not implement a receiver state machine that hunts for the sync mark in arbitrary traffic.
