# Plan (v1 implementation)

Updated 2026-11-11. Deadline 2027-01-18. Target: wiki/SPEC.md v1 on the TT 8x4 ihp-sg13cmos5l template, verified against an independent reference model, hardened with a passing precheck.

## Milestones

| # | Milestone | Acceptance | Owner role |
|---|---|---|---|
| M0 | Infrastructure | Local OSS CAD Suite verified; pod + volume + HTTPS; TT template smoke harden at 8x4 CMOS5L | Orchestrator / physical flow |
| M1 | Machine description + spec | `code/md/machine.py`, `gen.py --check`, `encode.py`, `wiki/SPEC.md` | Orchestrator |
| M2 | Reference model | `sim/reference/metronome/` cycle model of SPEC behind the tt_um pins; unit tests | Reference model |
| M3 | RTL | `code/rtl/` tt_um_metronome per SPEC; Verilator -Wall clean; directed cocotb tests; Yosys area | Architecture/RTL |
| M4 | Toolchain | Assembler, config directives, burst rule, worst-case burst length, SPI load stream; UART TX example | Toolchain |
| M5 | Lockstep | cocotb harness runs RTL and model cycle by cycle on identical pin stimulus (host-link program load included) and compares all outputs; random-program generator | Verification |
| M6 | Protocols | UART TX/RX, SPI controller, I2C controller, each with an independent checker; then Ethernet 10BASE-T TX and RX (Manchester, CRC-32 vs zlib) | Toolchain + verification |
| M7 | Physical | Full design hardened on the pod with SRAM macros; precheck; 60 MHz setup/hold; gate-level sim of a protocol test | Physical flow |
| M8 | Write-up | ARCHITECTURE refresh, ISA, toolchain, verification write-up | Orchestrator |

Stretch (in order): static response-time check across engines sharing a core; state-machine extraction of programs; low-speed USB; fifth pin-cell input.

## Workstream ownership (parallel phase, 2026-11-11)

| Owner | Writes | Reads |
|---|---|---|
| Reference model agent | `sim/reference/**` | `code/md/*`, `wiki/SPEC.md`, `wiki/ISA_TABLES.md` |
| RTL agent | `code/rtl/**` (except `code/rtl/gen/`, generated), `code/tests/rtl/**` | same |
| Toolchain agent | `code/host/**`, `wiki/TOOLCHAIN.md` | same |
| Orchestrator | `code/md/**`, `wiki/SPEC.md`, `code/flow/**`, `code/tests/lockstep/**`, `BOTS/**`, README | all |

Spec ambiguities found by any agent are reported to the orchestrator, which amends SPEC.md / machine.py and records a DECISIONS entry. Agents do not edit the spec.
