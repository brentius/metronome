# UART-to-SPI bridge board recipe

The bridge buffers up to four UART bytes from `uio_in[0]` in data SRAM and
forwards each as an SPI mode-0 transaction on dedicated outputs. The board
recipe uses an external UART peer and a logic analyser or SPI peer.
[Program](uart_spi_bridge.mas)

## Pin map

| Signal | Chip pin | Tiny Tapeout pin | Direction | Notes |
|---|---|---|---|---|
| UART RX (peer TX) | P0 | `uio[0]` | input | 120000 baud, 8N1, idle high; 3x majority sampling |
| SPI SCK | O8 | `uo[2]` | output | 120 kHz, mode 0, idle low |
| SPI MOSI | O9 | `uo[3]` | output | MSB first, stable at the rising edge |
| SPI CS_N | O10 | `uo[4]` | output | active low, frames each byte |
| Ground | — | GND | — | common ground with the peer |
| Host link | — | `ui[0..2]` / `uo[0..1]` | — | reserved for the RP2350 image loader; do not repurpose |

`uo[2..4]` are dedicated outputs, so no `uio_oe`/output-enable setup is needed. `uio[0]` is a
bidirectional pin used only as an input here.

## Rates

| Item | Value | Derivation |
|---|---|---|
| Chip clock | 60 MHz | Required clock for the rates below |
| UART bit | 500 cycles | 120000 baud = 60 MHz / 500 |
| UART frame | 5000 cycles | 10 bits, 8N1 |
| SPI SCK | 120 kHz | line period 500 cycles, tap at 250 |
| SPI byte | 4000 cycles | 8 SCK periods |
| Queue depth | 4 bytes | S0 at DATA RAM `0x000..0x003`, one-shot |

Because an SPI byte (4000 cycles) is shorter than the next UART frame (5000 cycles), the SPI
side drains while the next UART frame is being received. The model test asserts that every
CS_N-low window overlaps the next frame's input window by more than 1000 cycles.

## Build the image

From the repository root:

```sh
cd code/host2
python -m metronome2_tools.asm examples/uart_spi_bridge.mas -o ../../build/uart_spi_bridge.json
python -m metronome2_tools.check examples/uart_spi_bridge.mas
```

Expected: `checks passed: SPEC v2 10.4`. The image is 53 host writes / 42 frames / 851 data
bytes; at SCK = clk/16 its calculated load time is 2.084 ms (from
`python -m board.board_cli plan ../../build/uart_spi_bridge.json`).

## Load the image on the board

Copy the board package and image, then open one MicroPython REPL:

```sh
mpremote fs cp -r code/host2/board :
mpremote fs cp build/uart_spi_bridge.json :
mpremote repl
```

Keep the same board connection for the load and subsequent register access.
`Board.connect()` selects the chip and asserts reset each time.

```python
from board.ttboard_adapter import Board, load_image_file

board = Board.connect(clock_hz=60_000_000)
board.tt.uio_oe_pico.value &= ~1  # Let the UART peer drive uio[0].
host = board.host()
host.reset()
load_image_file(host, "uart_spi_bridge.json")
assert host.read_id() == 0xA2
```

The image starts the program, arms UART receive and starts the SPI bit
clock. Hold the UART line high during reset and load.

## Drive the peer

1. **UART.** Send one to four 8N1 frames at **120000 baud, idle high** into `uio[0]`. The
   bridge is one-shot: the SPI shifter stops after the fourth byte, and a fifth good frame is
   dropped and reported, even after an SRAM read or SPI drain. Reset and
   reload the image to repeat a run.
2. **SPI.** Capture `uo[2]` (SCK), `uo[3]` (MOSI) and `uo[4]` (CS_N) at at least 1 MHz and decode
   **mode 0, MSB first**: on each rising SCK edge with CS_N low, take MOSI; every eight bits make
   one byte. CS_N is high between bytes and SCK stays low while CS_N is high.

Example peer bytes `A5 3C 81 00` should appear on MOSI in that order, each in its own CS_N frame.
The same bytes are visible in DATA RAM:

```python
print(bytes(host.read(0x1000, 4)).hex())
# -> a53c8100
```

Use the analyser or SPI peer to verify the output timing and bytes.

## Error checks on the board

- Send a frame with a low stop bit. The SPI output stays idle. Expect
  `bytes(host.read(0x2405, 1)) == b"\xe2"` and bit 1 set in `HOSTSTAT` at
  `0x2406`.
- After a fresh load, stop line 1 with `host.write(0x241a, b"\x00")` and
  send five good frames. Expect `HOSTOUT = 0xe3` and the first four bytes
  at `0x1000..0x1003`. Restart line 1 with
  `host.write(0x241a, b"\x01")`. It forwards the four buffered bytes in order
  and the SPI thread disables itself.

## Limits and evidence class

- The model tests cover exact bytes, overlap, SRAM contents, overflow and
  framing. Full-chip RTL lockstep exercises a real SPI load, four forwarded
  bytes and overflow. [Lockstep scenarios](../../tests/lockstep_v2/README.md#manchester-learning-and-uart-to-spi-bridge)
- The simulation uses cycle-level timing and a nominal UART peer. Physical
  measurements of clock accuracy, pad delays and board skew are pending.
- `HOST.OUT`/`HOSTSTAT` are error-only reports. The readiness flags are set-only and written by
  core 0 only; the SPI side reads them and uses pointer P0, so the flag write group has a single
  writer.
