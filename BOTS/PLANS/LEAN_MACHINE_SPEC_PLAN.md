# Lean machine-level specification of SPEC_V2 part B

Created 2026-11-20. Baseline `metronome-v4.0` at `b7b40687cc26419bed64a25c467ed91be65f28a9` plus the uncommitted working tree (the whole `code/tests/lean/` folder is untracked). User request: "write the machine-level spec, then verify it matches 1:1 with SPEC_V2".

## Objective

An executable, whole-chip Lean 4 specification of SPEC_V2 part B as it stands for v4 (sections 1 to 9a and 12.1 to 12.4, 13.1 and 13.2): one function `Machine.step : State → PinIn → State` at the `tt_um` pin boundary, written **only from the SPEC text** (plus the SPEC v1 sections it cites and the generated `machine.json` tables). It is independent of the Python model and the RTL. Later RTL cuts can target it instead of their local per-cut specs.

## What "1:1 with SPEC_V2" means here (decision, 2026-11-20)

Lean cannot read prose, so "1:1" is established by three independent checks. Each one fails closed:

1. **Clause trace, both directions.** A script splits SPEC_V2.md into numbered clauses: each code-block line, bullet, numbered item, table row and prose sentence, with ID `§<section>/<kind><n>` and a text hash. `spec_trace.toml` classifies every clause:
   - `machine` (implemented by named Lean declarations);
   - `theorem` (a calculated consequence, proved or stated about the spec);
   - `table` (numbers carried by the generated tables);
   - `informative` (rationale, cost, evidence status, with a reason);
   - `outside` (something the machine step does not model, such as the 12.5 model-diagnostic contract, the toolchain obligations of 10.4 or physical timing, with a reason).

   The checker fails in five cases:
   - an unmapped clause;
   - a stale hash (SPEC changed);
   - a mapped declaration missing from the Lean sources;
   - a public declaration in `Metronome.Machine.*` that no clause maps and that is not listed as a helper. This is the reverse direction: no behaviour without a clause.
   - a generated table out of date.
2. **Generated tables.** `Machine/Tables.lean` is generated from `code/md2/machine.json`, the source SPEC names for every number, by a script with `--check`.
3. **Semantic lockstep.** A compiled Lean executable runs the existing pin-level lockstep scenarios (`code/tests/lockstep_v2/scenarios*.py`: directed v2/v3/v4 plus random seeds) cycle by cycle against the Python cycle model (`sim/reference/metronome2`). The two are compared on outputs and a named architectural state dump every cycle. A mismatch is triaged into one of three outcomes:
   - a Lean transcription error (fix the Lean);
   - a Python model divergence from SPEC (record; do not edit the model without a decision);
   - a SPEC ambiguity or omission (record in DECISIONS as a SPEC fix candidate).
4. **Consequences** (later phase). Prove the SPEC's own "calculated" statements on the Lean spec: section 5 timing table, the 13.1 timing, and 3.2a "a hold only lengthens beats". A statement that fails to prove is a SPEC error.

Independent review by a different model follows: clause-by-clause SPEC versus Lean.

## Interface contract (shared by all workstreams)

- Lean lives in `code/tests/lean/Metronome/Machine/` (namespace `Metronome.Machine`), imported from `Metronome.lean` as `import Metronome.Machine`. The library keeps `-DwarningAsError=true`, Lean 4.35.0 and core libraries only. `Lean.Json` (`import Lean.Data.Json`) is allowed in the executable only.
- Executable `machine-sim` (`lean_exe`, root `MachineSim/Main.lean`), stdin/stdout line protocol, one cycle per line:
  - in: `ui uio rst_n` (decimal) applies one clock cycle with those pin values;
  - out: one JSON object holding the state **after** that cycle (the values in cycle t+1) and the pins it drives.
  - `reset` on stdin returns to power-on state; `quit` exits. Initial state: everything 0, including program and data memories (the lockstep bench zeroes the SRAMs).
- State dump keys (both sides emit exactly these; a key a side cannot produce is listed with a reason in `code/tests/machine_lockstep/EXCLUDED.md`):
  - pins: `uo_out`, `uio_out`, `uio_oe`;
  - line l: `L{l}.PH RUN ARM REN HELD FIRST SC SP FIRED W SN REM STAGED COMMITTED TAPMISS` (W packs `{B1,A2,A1,A0}` into bits 3..0);
  - thread t: `T{t}.PC EN READY RUNNING ARMED LATE OVR`;
  - core c: `C{c}.XV IR RV FPC XT XL RR`;
  - units: `F FP A Z C N R0 R1 R2 R3`, `SH{k}.D CNT LEN MSB`, `CNT{k}.V`, `LF{k}.S`, `P0.PTR D RDY`;
  - stream k: `S{k}.POS BIDX BA CUR CV WB WV RQ LD PEND PV STARVED`;
  - control: `RUN IRQEN CONFLICT MEMHAZ CWOVR INB INV INVP OUTB OUTV`;
  - v3: `FREEZE FRZ FRZD MEN MISR CEN EMASK DC`;
  - v4: `CWA CWV CWQA CWQD BWP RPL RLV`;
  - memories: `DMEM.sum = Σ_i mem[i]·(i+1) mod 2^32` over the 2,048 data bytes, and `PMEM{c}.sum` defined the same way over the 2,048 little-endian bytes of core c's program memory.
- Python side: `code/tests/machine_lockstep/` (new). It holds the model-state dumper (reads model attributes and never modifies `sim/reference`), the pipe driver, the pytest entry and the triage log.
- Clause tooling: `code/tests/lean/spec_trace/` (`clauses.py`, `check_trace.py`, `spec_trace.toml`).

## Workstreams

| ID | Owner | Owns | Depends on |
|---|---|---|---|
| A | spec writer (Opus) | `Metronome/Machine/**`, `MachineSim/**`, the lakefile `lean_exe` entry, `gen_tables.py`, the `machine`/`theorem`/`table` rows of `spec_trace.toml` | SPEC text only. Must not read `sim/reference`, `src/` or other `code/tests/lean/Metronome/*.lean` semantics |
| B | tooling (Sonnet) | `spec_trace/clauses.py`, `check_trace.py`, the initial `spec_trace.toml` with every clause unmapped plus pre-filled `informative`/`outside` rows | none |
| C | harness (Sonnet) | `code/tests/machine_lockstep/**` | the contract above; runs fully once A's exe exists |
| D | orchestrator | integration, triage, `Metronome.lean`, README, STATUS/DECISIONS | A, B, C |
| E | later | consequence theorems, independent review | A |

## Status

- 2026-11-20: plan written; A, B and C launched.
