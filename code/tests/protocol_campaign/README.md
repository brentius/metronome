# Metronome protocol pin campaign

This campaign checks that programs loaded through the host SPI pins generate bounded protocol wire traces using the line engine, instruction memory, and GPIO lookup tables. Each RTL or routed-netlist test compares every output pin on every cycle against `sim/reference/metronome2`, then decodes the observed GPIO cells. A corrupted-pin negative control tests the exact waveform comparison. The individual cases also use a protocol-specific mutation to test the decoder.

The images replay precomposed digital frames. The per-case recipes specify which role, framing, checks, timing, and electrical assumptions each trace covers. See the [host examples](../../host2/examples/) for firmware that processes live inputs and [the Score library](../../../wiki/PROTOCOL_LIBRARY.md) for higher-level protocol definitions.

## Coverage

The chip runs at a nominal 60 MHz. The runner uses a 16,667 ps clock period with alternating 8,333/8,334 ps half-cycles, and samples pins 8,000 ps after the rising edge. The cycle periods below are the programmed waveform cell durations.

The catalog has **50 protocol families and 54 wire vectors**. It includes 33 published or de facto interfaces and 17 original protocols. SPI modes and I²C rates count once per family.

### Original campaign vectors

| Case | Pins and bounded vector | Scope and limits |
|---|---|---|
| `uart` | O0, 1 Mbit/s, two 8N1 bytes `A6 39` | TX framing and data; no receive endpoint |
| `spi_mode0` … `spi_mode3` | O0 SCK, O1 MOSI, O2 active-low CS; bytes `96 2D` | CPOL/CPHA, setup/sample/return edges and CS framing; MISO is not driven by a target |
| `i2c_100k` | O0 SCL, O1 SDA; START, address `0x50` write, ACK, byte `A5`, ACK, STOP | Precomposed combined bus trace; ACK lows are waveform cells, not a dynamic target response. Open-drain release/drive and pull-ups are represented |
| `i2c_400k` | Same trace at 400 kHz, 50-cycle cells | SCL low is 100 cycles (1.667 µs), high is 50 cycles (0.833 µs), and bus-free time after STOP is 100 cycles (1.667 µs), calculated at 60 MHz |
| `usb_ls` | O0 D−, O1 D+; DATA0 packet `5A`, sync/PID, CRC16, stuffing and SE0 EOP | Low-speed NRZI/J-K pair replay at 1.5 Mbit/s; no attach, reset, handshake, enumeration or retry behavior |
| `ethernet_10baset` | O0/O1 differential TX; `55` preamble ×7, `D5` SFD, body `12 A6` | Manchester at 10 Mbit/s (six 60 MHz cycles per bit, three per half-bit); no Ethernet FCS or complete MAC frame |
| `jtag` | O0 TCK, O1 TMS, O2 TDI | TAP reset, idle, DR select/capture, 32 zero bits, update and idle; no target/TDO response |
| `swd` | O0 SWCLK, O1 SWDIO; O3 mirrors SWDIO drive enable | Four idle clocks (SWDIO low), host request fields APnDP=1, RnW=0, A2=1, A3=0, parity/stop/park, then four released turnaround clocks; no target ACK/data phase |
| `ps2` | O0 clock, O1 data; byte `5A` | One 11-bit frame, odd parity, open-drain levels, 16.7 kHz clock. Data changes on rising edges before the following falling-edge sample |
| `can` | O0 recessive/dominant bus abstraction; 500 kbit/s | Four recessive idle bits, then classical 11-bit ID `123`, DLC 1, data `A5`, CRC-15, stuffing, unacknowledged ACK slot and EOF; no analog transceiver, arbitration or retransmission |
| `custom_hdlc` | O0; flag, payload `7E 7D A5`, CRC-16/CCITT and zero stuffing | Invented bounded protocol; CRC is non-reflected, init `FFFF`, poly `1021`, transmitted MSB-first |
| `custom_diffman` | O0/O1 differential pair; preamble/sync/payload `55 D5 3C` | Invented differential-Manchester convention defined by the waveform builder and decoder; not a standard |

UART, SPI, I2C, low-speed USB, 10 Mbit Ethernet, JTAG, SWD, PS/2 and CAN are the competition's named target families. The two custom vectors provide examples of reprogramming for new framing and line codes.

### Clocked and parallel interfaces

| Case | Demonstrated behavior |
|---|---|
| [`biss_c_position_fragment`](cases/clocked/biss_c_position_fragment/) | Encoder response with position, status, and inverted CRC-6 |
| [`hc595_shift_latch`](cases/clocked/hc595_shift_latch/) | Cascaded shift, output latch, and separate enable |
| [`hub75_row_fragment`](cases/clocked/hub75_row_fragment/) | One red lane, blanked latch, and display enable |
| [`i2s_philips`](cases/clocked/i2s_philips/) | Stereo samples with word select leading the MSB |
| [`microwire_93c46_write`](cases/clocked/microwire_93c46_write/) | EEPROM write opcode, address, and 16-bit data |
| [`mipi_rffe_register_write`](cases/clocked/mipi_rffe_register_write/) | Addressed register write with an SSC, odd parity, and bus park |
| [`qspi_dual_io_fragment`](cases/clocked/qspi_dual_io_fragment/) | Serial flash command and address followed by two-bit read data |
| [`sd_native_cmd0`](cases/clocked/sd_native_cmd0/) | Native SD GO_IDLE_STATE command with CRC-7 |
| [`ssi_absolute_encoder`](cases/clocked/ssi_absolute_encoder/) | Clocked absolute position and post-frame pause |
| [`tdm_pcm_short_frame`](cases/clocked/tdm_pcm_short_frame/) | Four PCM slots following a short frame-sync pulse |
| [`ti_ssi_frame`](cases/clocked/ti_ssi_frame/) | TI synchronous serial frame sync and falling-edge data capture |
| [`ws2801_led_frame`](cases/clocked/ws2801_led_frame/) | Two clocked RGB pixel words |

### Timing and control interfaces

| Case | Demonstrated behavior |
|---|---|
| [`dali_forward`](cases/timing/dali_forward/) | Manchester-coded address and command with idle stop cells |
| [`dmx512_slot`](cases/timing/dmx512_slot/) | Break, mark after break, null start code, and one 8N2 slot |
| [`dshot300`](cases/timing/dshot300/) | Duty-coded throttle, telemetry flag, and checksum |
| [`irda_sir`](cases/timing/irda_sir/) | Logic-zero pulse envelope for one asynchronous frame |
| [`lin_header`](cases/timing/lin_header/) | Break, sync byte, and parity-protected identifier |
| [`mdio_c22`](cases/timing/mdio_c22/) | Clause 22 read with preamble, turnaround, and resolved data |
| [`midi_program`](cases/timing/midi_program/) | MIDI Program Change status and data bytes |
| [`nec_repeat`](cases/timing/nec_repeat/) | Infrared repeat envelope with leader, space, and tail |
| [`rc5_manchester`](cases/timing/rc5_manchester/) | RC-5 bi-phase envelope with toggle, address, and command |
| [`sent_fast`](cases/timing/sent_fast/) | Tick-based fast channel with synchronization and CRC-4 |
| [`sony_sirc`](cases/timing/sony_sirc/) | SIRC pulse-width envelope with device and command fields |
| [`ws2812_pixel`](cases/timing/ws2812_pixel/) | One pulse-coded GRB pixel word |

### New original protocols

| Case | Demonstrated behavior |
|---|---|
| [`ack_nack_window`](cases/original/ack_nack_window/) | Clocked command with a response window and a retry |
| [`block_parity_grid`](cases/original/block_parity_grid/) | Serial payload with row, column, and overall parity |
| [`credit_pulse`](cases/original/credit_pulse/) | Open-drain pulse-width request, credit denial, and grant |
| [`gray_telemetry`](cases/original/gray_telemetry/) | Gray-coded telemetry with a sample strobe |
| [`halfduplex_turnaround`](cases/original/halfduplex_turnaround/) | Shared data and explicit ownership windows |
| [`phase_lock_preamble`](cases/original/phase_lock_preamble/) | Alternating training, a sync nibble, and a resynchronization marker |
| [`ppm_quaternary`](cases/original/ppm_quaternary/) | Two bits per pulse-position symbol and a separate sync pattern |
| [`quad_nibble_bus`](cases/original/quad_nibble_bus/) | Four parallel lanes, length framing, and XOR parity |
| [`quadrature_phase`](cases/original/quadrature_phase/) | Payload bits encoded as opposite phase-rotation directions |
| [`stretched_shift`](cases/original/stretched_shift/) | Shift frame with a signaled clock stretch |
| [`tally_delimited`](cases/original/tally_delimited/) | Length conveyed by the run length of the delimiter |
| [`token_ring_slot`](cases/original/token_ring_slot/) | Three preassigned node slots on one open-drain lane |
| [`triad_route`](cases/original/triad_route/) | Interleaved virtual channels with ternary checksums |
| [`weave_strobe`](cases/original/weave_strobe/) | One transition per bit across data and strobe lanes |
| [`width_code_ir`](cases/original/width_code_ir/) | Pulse-width marks with a separate synchronization symbol |

Each directory has a wire contract with its sources or original specification, an encoder, and a decoder that consumes sampled pin cells. `run_campaign.py --case NAME` loads that protocol's program over SPI and verifies the resulting trace.

Each case reads runtime status over the host SPI link after capture. The original vectors read all runtime blocks, and the individual cases read `CTRL.ERRSUM`. The bench checks TAPMISS, LATE, OVR, STARVED, CONFLICT, MEMHAZ, and CWOVR. The runner preserves stimulus, sampled pins, resolved wire traces, per-case XML and logs, and hashes in a fresh output directory for every run.

## Run

Use Python 3.12, cocotb 2.1 and Icarus Verilog 14-devel from the local OSS CAD Suite. In PowerShell:

```powershell
. .\code\tools\env.ps1
python code\tests\protocol_campaign\run_campaign.py --repo . --out data\raw\protocol_campaign_rtl_20261115T2000Z
```

Run the fast contract checks before full-chip simulation. They build each image, decode the logical cells, and exercise the new decoders' negative controls.

```powershell
python -m pytest code/tests/protocol_campaign -q
```

Run one or more selected cases during iteration:

```powershell
python code\tests\protocol_campaign\run_campaign.py --repo . --out data\raw\protocol_campaign_smoke_20261115T2000Z --case uart --case spi_mode0
```

For a hardened netlist, supply the routed netlist and the IHP standard-cell Verilog directory. For SDF, run one corner per fresh output directory:

```powershell
python code\tests\protocol_campaign\run_campaign.py --repo . --netlist <r4b-netlist.nl.v> --cells <sg13cmos5l_stdcell-model-dir> --out <new-gate-output-dir>
python code\tests\protocol_campaign\run_campaign.py --repo . --netlist <r4b-netlist.nl.v> --cells <sg13cmos5l_stdcell-model-dir> --sdf <corner.sdf> --out <new-sdf-output-dir>
```

SDF simulation is supplemental functional evidence. The Icarus converter omits SRAM macro SDF and cell-to-cell INTERCONNECT delays, and Icarus does not enforce SDF timing checks. Sampling outputs 8 ns after an edge does not establish timing closure; use the routed STA reports for that.

## References

- [Jane Street competition brief and FAQ](https://blog.janestreet.com/protocol-emulator-asic-competition/) — target protocol families, GPIO and clock constraints, submission verification expectations.
- [NXP UM10204, I2C-bus specification and user manual](https://community.nxp.com/pwmxy87654/attachments/pwmxy87654/other/18306/1/UM10204_I2CSpec.pdf?inline=true) — START/STOP, ACK, standard/fast-mode timing.
- [USB-IF USB 2.0 specification](https://www.usb.org/usb2) — low/full-speed packet and physical-layer reference.
- [IEEE 1149.1 Working Group](https://grouper.ieee.org/groups/1149/1/) — TAP and boundary-scan architecture.
- [Arm, low pin-count debug interfaces](https://developer.arm.com/-/media/Arm%20Developer%20Community/PDF/Low_Pin-Count_Debug_Interfaces_for_Multi-device_Systems.pdf) — SWD context; the production specification is the Arm Debug Interface Architecture Specification (ADIv5).
- [IBM Personal System/2 Hardware Interface Technical Reference](https://bitsavers.org/pdf/ibm/pc/ps2/Personal_System_2_Hardware_Interface_Technical_Reference_May88.pdf) — keyboard and auxiliary-device interface context.
- [Bosch, Classical CAN bit stuffing and CRC discussion](https://www.bosch-semiconductors.com/media/ip_modules/pdf_2/papers/icc_2015_mutter_1.pdf) — CRC-15 and stuff-bit context.
