# Live JTAG co-simulation with OpenOCD

[jtag_tap.mas](../../host2/examples/jtag_tap.mas) implements the 16-state TAP on the Metronome v4 instruction set. OpenOCD drives a real loopback TCP connection using its `remote_bitbang` adapter. The server translates adapter bytes into pin levels and returns the TDO pin. The TAP controller, shift registers, and update logic run on the simulated chip.

| Signal | Metronome | Tiny Tapeout pin | Timing |
|---|---|---|---|
| TCK | P0 | `uio_in[0]` | Each level lasts at least 32 chip clocks |
| TMS | P1 | `uio_in[1]` | Sampled at rising TCK after input synchronization |
| TDI | P2 | `uio_in[2]` | Sampled at rising TCK after input synchronization |
| TDO | O8 | `uo_out[2]` | Commits after falling TCK, holds through rising TCK |

Provide TMS and TDI setup to the input synchronizers and start with TCK low. Five rising edges with TMS high reset the TAP. The bridge maps TRST assertion (`t` or `u`) to that wire sequence and treats SRST and blink as unwired. O8 is a dedicated output. It drives zero from the first falling edge outside Shift-IR or Shift-DR. The demo implements a single TAP without a boundary-scan register. [OpenOCD remote_bitbang protocol](https://github.com/openocd-org/openocd/blob/master/doc/manual/jtag/drivers/remote_bitbang.txt)

| IR | Register | Capture and update |
|---|---|---|
| `0x1` | 32-bit IDCODE | Captures `0x4d455401`, the instruction selected by TAP reset |
| `0xf` and other unassigned opcodes | 1-bit BYPASS | Captures zero and delays the serial stream by one bit |
| `0x2` | 32-bit USERDATA | Captures the last committed word and commits shifted data on the Update-DR falling phase |

Capture-IR loads `0001`. IR and DR shift LSB first. The falling-phase thread latches the IR on Update-IR. USERDATA starts at zero on chip reset and survives TAP reset. The two follower lines disable all phase taps and use edge-sourced tap 0 to capture TMS and TDI independently. One line commits TDO on its falling-edge boundary. The 32-bit scan and persistent registers use the two on-chip LFSR units. The scan unit cancels the feedback term to implement a logical right shift with TDI inserted at bit 31.

## Run it

The test requires Python 3.12 or later, pytest, OpenOCD with `remote_bitbang`, and Icarus Verilog (`iverilog` and `vvp`). From the repository root on the project’s Windows machine, use PowerShell.

```powershell
$env:PATH = "$env:USERPROFILE\tools\oss-cad-suite\bin;$env:USERPROFILE\tools\oss-cad-suite\lib;$env:PATH"
$env:VERILATOR_ROOT = "$env:USERPROFILE\tools\oss-cad-suite\share\verilator"
python -m pytest code/tests/openocd -v
```

Set `OPENOCD_EVIDENCE_DIR` to a fresh directory to retain the raw logs and traces. The model and RTL tests each boot the same assembled program by clocking real host SPI pins at `clk/16`. The ending SPI read checks both the host interface ID and `ERRSUM` over MISO. The RTL case compiles the full Tiny Tapeout top with the IHP behavioral SRAM models from the shared [source list](../lockstep_v2/rtl_sources.py) in its own pytest temporary `sim_build` directory. A persistent `vvp` subprocess reads batches of pin levels and returns every cycle's `uo_out`, `uio_out`, and `uio_oe`. The test compares all three buses against `metronome2.Chip` on every cycle after external reset release, including the SPI boot and readback. OpenOCD receives TDO from the running RTL process. The testbench accesses the DUT through its top-level pins.

The positive session checks chain discovery, full four-bit Capture-IR, explicit IDCODE, BYPASS (`0xa5` returns `0x4a`), and a USERDATA round trip (`0xcafebabe`, then `0x12345678` read back). It also resumes IR and DR scans through Pause and Exit2 and verifies persistence across TAP reset. The negative session declares `-expected-id 0x12345678` and checks OpenOCD's mismatch diagnostic. OpenOCD can continue after a chain-ID mismatch, so the Tcl script compares its discovered ID with the declared value and uses `shutdown error` to make the mismatch produce a nonzero process exit. [OpenOCD scan commands](https://www.openocd.org/doc/html/JTAG-Commands.html), [OpenOCD chain initialization](https://github.com/openocd-org/openocd/blob/master/src/jtag/core.c)

[Archived run report](../../../data/processed/openocd_20261207/report.md)
