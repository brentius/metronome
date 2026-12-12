# Toolchain and host

Owns `code/host/`: assembler, burst-rule check, static timing (worst-case burst and response time), program image writer, host-link driver and example programs (UART, SPI, I2C, Ethernet, and at least one protocol the design was not written for).

- The assembler reads the machine description; it never hard-codes encodings.
- Rejecting a program is a feature: errors name the burst, the path and the violated budget.
- Example programs demonstrate flexibility: short, commented, tested against independent checkers.

Handoff: tools changed, programs added, tests (`pytest code/host`), known limitations.
