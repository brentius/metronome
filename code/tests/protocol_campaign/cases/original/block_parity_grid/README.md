# Block Parity Grid

Block Parity Grid is an original single-wire error-detecting frame. Sixteen data bits are laid out as a 4x4 grid and protected by both row and column parity, plus an overall parity bit. This catches every single-bit error, every odd-weight error pattern and every two-bit error, including the diagonal pairs that a single checksum can miss. It is a useful pattern for a slow telemetry link that retransmits on any detected fault.

## Wire contract

- O0 carries non-return-to-zero bits, one cell per bit, 12 chip cycles per cell (200 ns at 60 MHz).
- Two `0` cells are idle, then a `1` start cell, then 25 protected bits: 16 data bits row-major from bytes `B7 3D` MSB first, four even row-parity bits, four even column-parity bits, and one overall even-parity bit over the preceding 24. Two `0` cells close the frame.
- There is no address, retry, correction or target response.

## Bounded trace and limits

The decoder recomputes every row and column parity relation and the overall parity, then reconstructs the two payload bytes. Its negative control flips a data bit, which is caught simultaneously by its row and column checks.

Two-dimensional parity detects but does not correct errors, and a deliberately constructed even-weight pattern can pass all checks; the trace claims detection only for the modeled block. Only one block size, one static payload and one frame are replayed. A live link would need a framing counter, a retry policy and a defined behavior for detected corruption.
