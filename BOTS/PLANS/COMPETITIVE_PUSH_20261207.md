# Competitive Push Execution Plan (2026-12-07)

**Status:** Items 2 & 4 completed and verified (2026-12-07; Hardcaml Linux CI run pending; frozen v4 RTL unchanged). Items 1 & 3 next.  
**Target deadline:** 2027-01-18 (~6 weeks remaining).  
**Baseline:** Branch `metronome-v4.0`, HEAD `1b9257d` plus existing uncommitted working-tree work (`code/tests/protocol_campaign/cases/`, `code/host2/transcribe/fw_manchester.py`, `code/host2/examples/uart_spi_bridge.mas`, `lean/Metronome/E2E/`).  
**Hard constraints:**
- **Do not edit `src/` or `lean/`.** Frozen v4 RTL remains untouched (user will decide on a future v5 later; whole-stack Lean 4 + ASIClib formalization of new demos/certificates is staged for a later phase).
- **Do not commit, push, or overwrite unrelated dirty files.**
- **All parallel delegates use `isolation: "shared"`** with strictly disjoint file ownership and separate simulation build directories.

---

## 1. Competitive Gap Baseline

Comparison against **Nuntius** (`AKLN0401/Nuntius`) and **Wirelingo** (`josusanmartin/wirelingo`, 3-core `ttihp27a`):

| Dimension | Metronome v4 (Baseline) | Nuntius | Wirelingo (`ttihp27a`) |
|---|---|---|---|
| **Strengths we hold** | Whole-chip **RTL-extracted** Lean 4 refinement (`ChipCut.trace_refines'`), Lean-to-SPI MISR digest, **true on-chip autonomous learning** (`CW`), 60 MHz signoff with 0 slew violations (`+1.463 ns` slow setup), 4 lines / 6 threads / 2 KB SRAM | 60 MHz (`3,830` max-slew warnings), HW 32b lane + 8-state LCT, 12 Mbit/s USB-FS, 3/3 drand GL blind trial | 50 MHz zero-waiver public CI (`+0.069 ns` slow setup), 152 manual-ISA Lean theorems, `Pulse-Teach` (host-compiled) |
| **Gaps targeted** | Root `README.md` 0 bytes; no `sigrok`/OpenOCD/Hardcaml outside oracles; `scorec` refuses `C2`/`C4`/`C5`; learning demos lack adversarial silent-reject/recovery suite; v4 netlist/CI/slow-SDF not public | **sigrok 48/50**, **OpenOCD JTAG**, **Linux USB/IP & ARP**, polished site + 3D GDS + shmoo + power | **sigrok**, **Linux/KV260 FPGA**, **Hardcaml twin** + `eqy` 10,754/10,754, **7 slow-SDF flagship demos**, OCaml DSL + **Browser Studio** |

---

## 2. Five-Item Non-RTL Roadmap

| Item | Priority / State | Scope |
|---|---|---|
| **Item 2 — Outside oracles, real SW & Hardcaml** | **DONE (2026-12-07; Hardcaml Linux CI pending)** | (2A) `sigrok-cli` independent decoding + negative controls across 50-family campaign & `uart_spi_bridge`; (2B) unmodified OpenOCD (`remote_bitbang`) driving a live Metronome v4 JTAG TAP (`jtag_tap.mas`) on model & full-chip Icarus RTL; (2C) Hardcaml twin of `md2_line`, OCaml `.score` DSL, Yosys/`eqy` equivalence harness, and Linux CI workflow (OCaml build pending CI). |
| **Item 4 — `scorec` gap closure & hardened v4 demos** | **DONE (2026-12-07)** | (4A) Closed `scorec` gaps `C2` (`stuff` & `differential` senders), `C5` (fixed-width non-star `dup` for JTAG probe), and `C4` (`shared_gen.py` for 1-Wire master, MDIO STA, SWD host) + 6-role RTL lockstep; (4B) Adversarial multi-protocol on-chip learner (`fw_auto_learn.py`: UART + Manchester, 23 silent rejects, no-reset recovery) and 3-protocol concurrent hub (`tri_protocol_hub.mas`) + RTL lockstep. |
| **Item 1 — Proof -> Netlist -> Slow-SDF -> Digest chain** | **NEXT** | Run `eqy` RTL↔routed-netlist equivalence on frozen v4 netlist, land reproducible public GitHub Actions `gds.yaml` + `test.yaml`, run slow-corner SDF simulation on all flagship demos, add post-route power table & RTL coverage metrics. |
| **Item 3 — Submission UX & Judge Experience** | **NEXT** | Write flagship root `README.md` (currently 0 bytes), upgrade `docs/info.md`, build one-command `judge_replay.py`, and ship an offline/hosted interactive browser explorer/Studio. |
| **Item 5 — FPGA Hardware Evidence** | **OPTIONAL (User HW)** | Port `src/` SRAM wrappers to an FPGA board + RP2350 for live on-chip learning and Lean MISR digest readback (labeled FPGA, not silicon). |

### Explicitly Deferred Stages
- **Lean 4 + ASIClib whole-stack formalization:** Scheduled after Items 2 & 4 land (user-directed later phase).
- **Metronome v5 RTL exploration:** Candidates `R1` (stream-to-line serializer), `R2` (hardware bit-stuffing), `R3` (dual-`MOD`), `R4` (maskable follower `TAPMISS`), `R5` (faster host SPI/QSPI), and `R6` (`frz` fanout fix + distributed line latches) — deferred until user decides after reviewing non-RTL progress.

---

## 3. Active Delegate Ownership & Acceptance Matrix (Items 2 & 4)

| Delegate | Model | Owned Paths (Strict) | Acceptance Criteria | Status |
|---|---|---|---|---|
| **2A** (`sigrok`) | Claude Sonnet 5.5 (`high`) | `code/tests/sigrok/**`, `data/raw/sigrok_20261207/**`, `data/processed/sigrok_20261207/**` (+ user-space `C:\Users\b_yee23\tools\sigrok-cli`) | Real `sigrok-cli` VCD decode across compatible 50-family cases + >=10 RTL captures + >=5 negative-control mutated VCDs; honest classification report | **DONE:** 16/50 `PASS` (+`uart_spi_bridge`), 3 `DECODER_LIMIT`, 4 `VECTOR_LIMIT` (`can`, `swd`, `midi_program`, `dali_forward` bugs caught), 27 `NO_SIGROK_DECODER`; 34 RTL VCDs (8.28M cycles); 11/11 neg controls; main smoke 6/6 pass |
| **2B** (`openocd`) | GPT-6.2 Sol (`high`) | `code/host2/examples/jtag_tap.mas`, `code/tests/openocd/**`, `data/raw/openocd_20261207/**`, `data/processed/openocd_20261207/**` | Unmodified `openocd.exe` (`remote_bitbang`) executes `scan_chain` (`0x4D455401`), `BYPASS`, `USERDATA` 32b write/read (`0xCAFEBABE`), negative IDCODE fail, 0 RTL/model mismatches, 0 HW error flags | **DONE:** Main-verified 3/3 pass (static 88+13w, model + live full-chip RTL 235,260 cycles, 0 mismatches, `ERRSUM=0x00`) |
| **2C** (`hardcaml`) | Claude Opus 5.5 (`high`) | `code/hardcaml/**`, `.github/workflows/hardcaml.yaml`, `data/raw/hardcaml_20261207/**`, `data/processed/hardcaml_20261207/**` | Complete Hardcaml `md2_line` twin + `.score` DSL + `Cyclesim` test + `equiv_make`/`eqy` scripts + `.github/workflows/hardcaml.yaml`; Yosys smoke check locally; honest labeling of Linux CI status | **DONE (CI pending):** Yosys self-equiv (495 cells), EQY (80/80), proxy (443 cells / 73/73), 6/6 mutant rejections, 226 Icarus checks, 3/3 golden `.score` checks pass; OCaml/Hardcaml compile & cross-equiv pending Linux CI |
| **4A** (`scorec` gaps) | GPT-6.2 Sol (`high`) | `code/scorec/scorec/{api,tx,flatten,plan,ctx,bus,shared_gen}.py`, `code/tests/score_lib/test_{library,hdlc,onewire,swd,mdio,jtag}.py`, `code/tests/scorec/test_{coding,compiled_gaps}.py`, `data/{raw,processed}/scorec_gaps_20261207/**` | Zero regressions on existing suite; `C2`/`C5`/`C4` compiled + cycle-model decoded + full-chip Icarus RTL lockstep (`test_compiled_gaps.py`) | **DONE:** `test_hostin_phase.py` 9/9 + main-verified 386 passed, 1 skipped (opt-in Wiegand), 1 xfailed (G6); 6/6 RTL locksteps incl. 590,116-cycle nominal 1-Wire archived; I2C byte-identical |
| **4B** (`demos_v4`) | Claude Opus 5.5 (`high`) | `code/host2/transcribe/fw_auto_learn.py`, `code/host2/examples/tri_protocol_hub.mas`, `code/tests/transcribe/test_fw_auto_learn.py`, `code/tests/lockstep_v2/test_flagship_demos_v4.py`, `data/{raw,processed}/demos_v4_hardened_20261207/**` | `fw_auto_learn`: >=10 valid (UART + Manchester), >=18 silent rejects, >=3 glitch-then-recover without reset; `tri_protocol_hub`: 3 simultaneous active protocols + SRAM buffering + MITM fault flag; full-chip Icarus RTL lockstep passing | **DONE:** Main-verified 45/45 learner model + 5/5 (`flag_tri_hub` RTL + 4 model); archived 53/53 full RTL run (195k–240k cycles each, 0 mismatches, `ERRSUM=0x00`) |

## 4. Follow-ups Identified (2026-12-07)
- **Fix 4 `sigrok`-caught campaign vectors (`code/tests/protocol_campaign`):** `can` (recessive idle before SOF), `swd` (SWDIO idle low before start bit), `midi_program` (mark before start bit), and `dali_forward` (invert data half-bits to match IEC 62386 high=low→high convention & update campaign decoder).
- **Run `.github/workflows/hardcaml.yaml` in Linux CI** to confirm Hardcaml v0.17 build, `Cyclesim`, and `md2_line_hc.v ≡ src/md2_line.v`.
- **Proceed to Items 1 & 3** (and later Lean + ASIClib formalization, plus user decision on v5).

---

## 4. Integration & Verification Commands

Run sequentially by the main agent after delegates finish (with OSS CAD Suite on `PATH`):
```powershell
$env:PATH = "C:\Users\b_yee23\tools\oss-cad-suite\bin;C:\Users\b_yee23\tools\oss-cad-suite\lib;$env:PATH"
$env:VERILATOR_ROOT = "C:\Users\b_yee23\tools\oss-cad-suite\share\verilator"
python -m pytest code/tests/sigrok -q
python -m pytest code/tests/openocd -q
python -m pytest code/tests/score_lib code/tests/scorec code/tests/score -q
python -m pytest code/tests/transcribe/test_fw_auto_learn.py code/tests/lockstep_v2/test_flagship_demos_v4.py -q
python -m pytest code/tests/host2 code/tests/md2 code/tests/protocol_campaign -q
```
