# Protocol emulator ASIC: agent roles

Read the project-root `AGENTS.md` (autonomy, delegation, model policy), then [COMMON.md](COMMON.md), then the one role you are using. These files are references to paste into real subagent assignments; their presence does not launch agents. `BOTS/AGENTS/` holds persistent role definitions only. Changing plans, status and decisions live in `BOTS/PLANS/` (start at its README). Both folders are Git-ignored and may be absent in another checkout.

| Role | Invoke for | Primary output |
|---|---|---|
| [Orchestrator](ORCHESTRATOR.md) | Choosing, bounding and integrating work across subsystems | Assignments, integrated handoffs, STATUS.md |
| [Architecture and RTL](RTL_AND_ARCHITECTURE.md) | Micro-architecture, machine description, synthesizable Verilog, timing/area budgets | RTL in `code/rtl/`, synthesis numbers |
| [Reference model](REFERENCE_MODEL.md) | Beat-level and cycle-level golden models in `sim/reference/` | Python models, vectors, lockstep traces |
| [Toolchain and host](TOOLCHAIN_AND_HOST.md) | Assembler, static timing check, program loader, example programs in `code/host/` | Toolchain, program images, host protocol |
| [Verification](VERIFICATION.md) | cocotb benches, independent protocol checkers, formal unit contracts, differential/random tests, gate-level sim | Tests in `code/tests/`, qualification evidence |
| [Physical flow](PHYSICAL_FLOW.md) | Tiny Tapeout/LibreLane hardening on the RunPod pod, precheck, 60 MHz timing, SRAM macros | `code/flow/`, raw reports in `data/raw/` |

## Interfaces between owners

- **Machine description** (`code/md/`) is the single source of truth for ports, units, guards and the instruction encoding. RTL tables, assembler and reference model are generated from it. Changes need RTL + toolchain + reference agreement and a DECISIONS entry.
- **Host link protocol and program image format** are shared by RTL and toolchain.
- **Timing contract** (wiki/ARCHITECTURE.md section 7 as amended in `BOTS/PLANS/DECISIONS.md`) is shared by RTL, reference model, toolchain and verification.

One owner per file at a time. A read-only reviewer may run beside an owner. Specialists return findings to the orchestrator, which integrates accepted results into `BOTS/PLANS/STATUS.md`.
