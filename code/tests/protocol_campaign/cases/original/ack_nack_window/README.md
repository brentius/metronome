# ACK/NACK Window

ACK/NACK Window is an original command and response frame with an explicit ownership marker. After the host clocks out a command, two cells marked target-owned carry ACK (steady low) or NACK (low then released high). The trace includes a NACK followed by a successful retry.

## Wire contract

- O0 is the open-drain data line (`od_mask = 0b001`), O1 is the host clock and O2 is OWNER (`1` host, `0` target). Each cell is 12 chip cycles (200 ns at 60 MHz).
- Two idle cells (`111`). Each transaction is a start cell (`data 0`, clock high, host owner), eight clocked bits MSB first (clock low then high per bit), a two-cell response slot (`OWNER = 0`, clock high), and a stop/idle cell. The second transaction immediately follows the first.
- Command `C3`; first response NACK, retry response ACK. Total 44 cells.

## Bounded trace and limits

The decoder checks the start envelope, samples the command on clock highs marked host-owned, and checks the target-owner marker and the two response bits. The negative control turns the first NACK into an ACK and violates the expected sequence.

One output replays the combined open-drain behavior, pulling O0 low for zero and releasing it for one. The OWNER pin records the scheduled owner. Separate host and target drive enables, live target decisions, and contention are outside the trace.
