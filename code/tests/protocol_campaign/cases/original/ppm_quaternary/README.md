# PPM Quaternary

PPM Quaternary is an original single-wire pulse-position modulation link. Each eight-cell symbol carries one pulse in one of four even positions, so a symbol encodes two bits with a fixed symbol duration. Unlike pulse-width coding, the receiver measures position, not duration, which keeps every symbol the same length and makes the demodulator mostly a counter.

## Wire contract

- O0 carries one active-high cell per pulse. Each cell is 12 chip cycles (200 ns at 60 MHz); one symbol is eight cells.
- Two `0` cells are idle, then a dual-pulse sync symbol with ones at offsets `1` and `5` (odd offsets never occur in data). Four data symbols follow, MSB pair first. In each data symbol exactly one pulse sits at an even offset: `0`, `2`, `4` or `6` for value `0`, `1`, `2` or `3`. Two `0` cells close the frame.
- Payload is `9B`, transmitted as groups `2, 1, 2, 3`. There is no address, checksum, repeat or target response.

## Bounded trace and limits

The decoder requires the exact dual-pulse sync, exactly one in-slot pulse per data symbol, an even pulse slot, and the correct payload. Its negative control deletes the pulse from the first data symbol.

The trace assumes a clock accurate enough to place all four positions and an idle line between symbols; it does not model multipath, pulse dispersion, adaptive timing recovery or variable symbol counts. Only four symbols are replayed, and the odd-slot sync is a simple fixed marker, not a checked checksum.
