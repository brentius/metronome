# V2 build steps 3 and 4: score language stage 1 and v2 RTL (plan, revised 2026-11-12 after D27)

Baseline: `metronome-v2.0` at f945c29 plus the **uncommitted** working tree:
- `wiki/SPEC_V2.md`: part B, the machine, draft 2 (adds the 3.2a hold);
- `wiki/SPEC_V2_SCORE.md`: part A, the score language, draft 2;
- the hold in `code/md2` and the model (32 model tests, 11 table tests).

`wiki/FORMAT.md` is gone, and part A replaces it.

Independence (V2_DESIGN 6):
- The reference codec and the compiler are written by different authors from `wiki/SPEC_V2_SCORE.md`.
- The v2 RTL is written by an author other than the model's (the orchestrator).
- Spec gaps go to the orchestrator, who edits the specs and records a D-entry. Delegates do not edit `wiki/SPEC_V2*.md`, `code/md2/` or `sim/reference/metronome2/`.

No worktree: the delegates share the working tree and own disjoint paths. Nobody commits; the owner decides the commit.

| Work | Owner | Owns paths | Depends on | Acceptance |
|---|---|---|---|---|
| Spec parts A and B | orchestrator | `wiki/SPEC_V2*.md`, `code/md2/`, model | | written (D27, O6 checked) |
| A. v2 RTL + lockstep | delegate (Opus, medium) | `src/` (v2 replaces v1), `test/`, `info.yaml` source list, `code/tests/rtl_v2/`, `code/tests/lockstep_v2/` | part B, model | Verilator `-Wall` clean; directed cocotb tests; lockstep against `metronome2` on every pin every cycle (directed and random programs, including the hold); TT template test passes; Yosys area |
| B. v2 assembler + static check | delegate (Sonnet) | `code/host2/`, `wiki/TOOLCHAIN_V2.md` | part B, `code/md2` | v1 syntax with v2 ports and a separate jump condition; `.line` config directive including hold; image to host writes; static check of part B 10.4; examples run on `metronome2` |
| C. parser + reference codec | delegate (Sonnet) | `code/score/`, `code/tests/score/` | part A | parses all part A 16 examples; AST; checks for names, ownership (10.2), decidability (7.6), duplex (7.8); per-role projection; encode/decode round trip on random frames; UART, SPI, I2C and Ethernet (zlib CRC) waveforms against independent decoders in `code/tests/protocols/` where present |
| D. compiler | delegate (Sonnet, different from C), after B and C | `code/scorec/`, `code/tests/scorec/` | B, C's parser | compiles UART send and receive first, then the other examples; runs on `metronome2`; pins decoded by C's codec match frame values |

Step 4 GDS gate: hardening the full RTL comes after lockstep passes, and is not in this plan.

## Execution checkpoint (2026-11-12, Sol continuation)

Initial acceptance complete, uncommitted over f945c29; see current STATUS and D31-D33. A: full RTL block/lint/template checks and 13 per-pin lockstep scenarios pass; synthesis 274,908.2868 um? standard-cell estimate. B: 67 assembler tests pass. C: 140 parser/codec tests pass. D: 45 compiler tests pass, UART/SPI/Ethernet both roles for the documented subset; SPI includes peripheral back-to-back frames and high-clock abort. I2C, tether, groups and Ethernet periodic link pulses remain future compiler work. Evidence and exact limitations: `data/raw/v2_resume_sol_20261112/README.md` and final_manifest.json. Physical hardening stays outside this plan. No commit or paid run performed.
