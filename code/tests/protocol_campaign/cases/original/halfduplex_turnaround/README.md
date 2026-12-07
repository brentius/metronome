# Half-Duplex Turnaround

Half-Duplex Turnaround is an original single-wire exchange with explicit ownership. A shared open-drain data line is driven by the host, then released while a second pin marks the direction window and a precomposed target reply appears. This models the common low-pin-count pattern where one wire carries both a command and a response and a separate direction or bus-grant pin removes ambiguity.

## Wire contract

- O0 is the shared data line, configured open-drain in this trace (`od_mask = 0b01`). O1 is DIR: `1` means host ownership, `0` means target ownership.
- Each cell is 12 chip cycles (200 ns at 60 MHz). O0 is active-high data with the usual start `0`, eight MSB-first data bits, even parity and stop `1`.
- Four idle cells (`O0=O1=1`), an 11-cell host frame for `5A`, two turnaround cells with O0 high and DIR low, an 11-cell target frame for `3C`, two more turnaround cells and two idle cells. Total 32 cells.
- Role: host command / target reply. There is no arbitration, collision detection, clock stretching or variable reply length.

## Bounded trace and limits

The decoder checks the DIR schedule, the high turnaround cells, and both payloads and parity bits. Its negative control corrupts one host data cell.

One programmed output replays the combined data states. DIR labels the intended owner. Independent driver arbitration, electrical rise time, and error recovery are outside the trace.
