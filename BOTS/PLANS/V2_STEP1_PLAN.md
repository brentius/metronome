# V2 build step 1: port tables and sizing run, implementation plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Fix the v2 port, guard, jump-subset and trigger tables in a v2 machine description, then measure the three riskiest area/flow items (latch configuration, stream unit, pipelined core) so V2_DESIGN section 4.8 can be confirmed or revised.

**Architecture:** The v2 machine description lives in `code/md2/` beside v1's `code/md/` until v2 RTL replaces v1 in `src/` (D22), so v1 tests stay green on the branch. Sizing RTL lives in `sim/numerics/v2_sizing/` (analysis, not the submission view). The latch bank is the one block taken through the real Tiny Tapeout GitHub Action on an isolated branch; the stream and core get Yosys area numbers with the IHP typical library.

**Tech Stack:** Python 3.12, pytest, Yosys/Icarus/Verilator from OSS CAD Suite (`code/tools/env.sh`), cocotb, IHP `sg13cmos5l` liberty at `build/pdk/sg13cmos5l_stdcell_typ_1p20V_25C.lib` (local, Git-ignored), `tt-gds-action@ttihp27a`.

**Spec:** `BOTS/PLANS/V2_DESIGN.md` (sections 4.1 to 4.8, 9, 10 step 1), `wiki/SPEC.md` (v1 semantics).

## Global Constraints

- 64-bit instruction word; three moves; 6-bit source, destination and move condition indices; 5-bit jump condition over a 32-entry guard subset in bits 59..63 (V2_DESIGN 4.5).
- Sources, destinations and guards each at most 64 entries; triggers at most 32.
- Units: 4 lines, 6 threads, 2 cores, 2 streams, 2 shifters, 3 counters, 1 raw pointer, 2 LFSRs, accumulator plus 4 scratch, 16 flags (V2_DESIGN 4.4).
- Output symbol 4 bits with write ports whole/data bit/XOR; input symbol 2 bits from two 5-input tables (4 samples + remembered bit); pin tables 5-input over 3 symbol bits + 2-bit SEG (V2_DESIGN 4.2, 4.3).
- Latches: `sg13cmos5l_dlhrq_1` with `sg13cmos5l_lgcp_1` clock gates, instantiated in one wrapper with a behavioural model; no inferred latches; strobes only from clock-gate cells; async reset released synchronously (V2_DESIGN 4.7).
- Evidence classes as AGENTS.md: Yosys numbers are "synthesized estimate"; CI results are attributed to the exact commit built.
- Do not edit `src/`, `code/md/`, `test/` or root README in this step; v1 stays buildable.

## Review Focus

1. Table overflow after later additions: the generator must fail loudly when any table exceeds its width (test in Task 1).
2. Jump subset entries that name a guard not in the guard table (test in Task 1).
3. Latch write during reset release, or a write strobe glitch from decoded address logic (gate-level delay test in Task 3 per V2_DESIGN 4.7).
4. Stream reload racing a program advance at a byte boundary (`STARVED` must not fire when the RAM is idle; test in Task 4).
5. Taken jump or pause discarding the fetched-ahead word: the wrong-path word must never execute a move (test in Task 5).

---

### Task 1: v2 machine description (orchestrator)

**Files:** Create `code/md2/machine.py`, `code/md2/gen.py`, `code/md2/machine.json` (generated), `wiki/ISA_TABLES_V2.md` (generated), `code/tests/md2/test_machine.py`.

**Interfaces — Produces:** `machine.SRC, DST, GUARD_CONDS: list[Port]`, `JUMP_GUARDS: list[str]` (32 guard names), `TRIGGERS: list[str]`, `FIELDS`, `SRC_ID/DST_ID/GUARD_ID/JGUARD_ID/TRIG_ID`, `WRITE_GROUPS: dict[str, list[str]]`, `CONFIG_BITS: dict[str, int]` (per-block configuration bit inventory), and `gen.py [--check]`.

- [ ] Tests: table limits (≤64/≤32), fields tile 64 bits with no overlap, every jump guard is a guard, every destination except NULL is in exactly one write group, config-bit total printed and within 1,300..1,700 (V2_DESIGN 4.7 says about 1,460), `gen.py --check` passes.
- [ ] Implement, generate, run tests, commit.

### Task 2: latch configuration bank (delegate)

**Files:** Create `sim/numerics/v2_sizing/rtl/cfg_latch_bank.v` (wrapper: `USE_IHP_CELLS` instantiates library cells, else behavioural), `sim/numerics/v2_sizing/rtl/cells_behav.v`, tests `code/tests/v2_sizing/test_cfg_latch_bank.py` (cocotb, Icarus), area script `sim/numerics/v2_sizing/area_latch.py`.

**Interfaces — Produces:** `module cfg_latch_bank #(parameter BYTES=8) (input clk, input rst_n, input [$clog2(BYTES)-1:0] waddr, input [7:0] wdata, input we, output [8*BYTES-1:0] q)`. One `lgcp` per byte. Write data is held stable by a flop stage so it is valid while the gate is open.

- [ ] Tests: reset clears all bits; a write changes only its byte; back-to-back writes to different bytes; write in the cycle reset releases is ignored.
- [ ] Yosys: area of a 182-byte (≈1,460-bit) bank vs. the same bank with `dfrbpq` flops and enables; record log and table under `sim/numerics/v2_sizing/`.

### Task 3: latch bank through the Tiny Tapeout flow (orchestrator + delegate)

Branch `sizing/latch-bank-<date>` from `metronome-v2.0` with a minimal top `tt_um_brentius_metronome` wrapping a latch bank written through the host SPI byte path, outputs reduced to pins. Push; require RTL test, GDS (lint, CTS, STA), precheck and GL jobs. Preserve run metadata and reports in `data/raw/latch_sizing_<sha>_<date>/`. Record clock-net count, slow-corner hold at the latch closing edge and lint result.

### Task 4: stream unit (delegate)

**Files:** `sim/numerics/v2_sizing/rtl/md2_stream.v`, `code/tests/v2_sizing/test_stream.py`, area log.

Contract from V2_DESIGN 4.4: one 32-bit lookahead word, byte reload without program help, `END`/`MARK`/`BYTE` guards, sticky `STARVED`, receive flush, rewind; RAM request/grant handshake. Tests: transmit 5 bytes LSB- and MSB-first; receive with flush of a 3-bit tail; `STARVED` when grant withheld, not when granted.

### Task 5: pipelined core (delegate, after Task 1)

**Files:** `sim/numerics/v2_sizing/rtl/md2_core.v` with a behavioural 256x64 program RAM and stub commons; `code/tests/v2_sizing/test_core.py`; area log.

Pipeline per V2_DESIGN 4.6: first instruction at trigger+3; sequential one per cycle; taken jump one idle cycle and discarded word; pause writes PC at no cost; dispatch after pause one idle cycle; round-robin over six threads. Tests: those timings, wrong-path word never writes, response bound `n + 2 + Σ(peer longest + 1)` on a two-thread example.

### Task 6: ledger update (orchestrator)

Fold measured numbers into V2_DESIGN 4.8 (marking each as synthesized estimate or flow-measured), DECISIONS (D22 tables, D23 sizing outcome), STATUS handoff, one milestone commit.
