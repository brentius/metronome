# UART execution digest fixture

The fixture loads the UART TX image over the host SPI link, clears and enables
the MISR, writes one byte to `HOSTIN`, then disables the digest and reads four
bytes from address `0x2464`. Each run spans 24,960 clocks, and the digest covers
the 9,064 output-register words at cycles `[14900, 23964)`.

| UART payload | MISR | SPI read order |
|---|---:|---|
| `0x00` | `0x15309501` | `01 95 30 15` |
| `0x55` | `0x3B0BB9E6` | `E6 B9 0B 3B` |
| `0xFF` | `0xE7972DB1` | `B1 2D 97 E7` |

## Reproduce the checks

Run the full-chip Icarus test with IHP behavioral SRAM models. It checks
actual MISO readback, the simulated output-register fold, the enable window,
and UART framing in the same run. `DIGEST_DUMP=path/to/run.csv` optionally
saves the pin samples and MISR state with one file per payload.

```sh
source code/tools/env.sh
python -m pytest code/tests/digest -q
cd lean
lake build Metronome.E2E.Protocols.Digest
```

The [Lean scenario](../../../lean/Metronome/E2E/Protocols/Digest.lean)
checks the UART frame and SPI read over the RTL-extracted cut, checks the
machine's digest register against the output-word fold, and proves the
three expected numbers by computation. It uses the existing table and
machine-side pin premises, fixed power-on contents, and the trusted Lean
native evaluator for the bounded fixture.

The [board recipe](../../host2/board/README.md#cycle-stepped-execution-digest)
uses manual clock pulses to reproduce the exact sequence with the pinned
SDK. Board runs are pending. The 32-bit MISR summarizes the output register
words and output enables, including values behind high-impedance
pads in the RTL. Matching a signature leaves the possibility of collisions
and gives no direct information about unobserved internal state.
