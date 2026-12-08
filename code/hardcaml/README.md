# Hardcaml twin of `md2_line` and the `.score` OCaml DSL

This directory contains two things:

1. **`Md2_line`**: a Hardcaml re-implementation of the Metronome line block `src/md2_line.v`. It covers the beat
   generator, hold/stretch, follower re-alignment, three taps with FIRED/TAPMISS, capture/snapshot/LUT input symbol,
   and the staged/committed output symbol with the D28 start commit. The v5 twin includes TMMASK, MOD2, direct stream
   TX/RX/duplex, and the line-coding table (LCT) with sticky LCTERR. The CI equivalence harness uses Yosys `equiv_*`
   and EQY to check the emitted `HAS_LCT=1` circuit against the hand-written RTL, with mutants as negative controls.
2. **`Score_dsl`**: a small typed OCaml DSL that builds Metronome `.score` protocol specifications and renders them
   as text the Python reference (`code/score`) accepts. It ships with examples for UART 8N1, SPI mode 0 and HDLC.

## Status on `metronome-v5.0`

| Item | Status |
|---|---|
| OCaml / Hardcaml sources (`lib/`, `bin/`, `test/`) | Statically audited for v5. Build, Cyclesim, Verilog and Score emission, and emitted-Verilog equivalence await the Linux `hardcaml` job. |
| Directed scenarios (`test/rtl/directed_tb.v`) | Icarus replay against the handwritten RTL covers both values of `HAS_LCT`. |
| Yosys/EQY harness (`equiv/`) | Local checks use `HAS_LCT=1` for RTL self-equivalence and comparison with the hand-transcribed proxy. Local results are in `data/processed/hardcaml_20261207/report.md`. |
| `.score` goldens (`scores/*.score`) | The three checked-in examples pass the Python checker and match the buses and decoded events in `code/score/lib`. OCaml byte-for-byte rendering awaits Linux CI. |

## Layout

| Path | Contents |
|---|---|
| `dune-project`, `hardcaml_metronome.opam` | dune 3.11 project. Dependencies: OCaml >= 5.1, `hardcaml`/`ppx_hardcaml`/`base`/`stdio` v0.17.x, `alcotest` (tests). |
| `lib/md2_line.ml{,i}` | `Map` (the `HO_LINE_*` offsets), `Line_cfg` (builds the 256-bit `cfg`), `I`/`O` interfaces, `create`, `circuit` |
| `lib/score_dsl.ml{,i}` | The DSL: wires, clock modes, symbols, recognisers, bit coding, CRCs, grammar, aborts, params; `check`, `to_string` |
| `lib/score_examples.ml` | `uart_8n1`, `spi_mode0`, `hdlc` written in the DSL |
| `bin/emit_verilog.ml` | `dune exec bin/emit_verilog.exe [-- -name NAME]` prints Verilog (default module `md2_line_hc`, `HAS_LCT=1`). Use `-- -no-lct` to emit a line for `HAS_LCT=0`. |
| `bin/emit_scores.ml` | `dune exec bin/emit_scores.exe -- OUTDIR` writes the example `.score` files |
| `test/test_md2_line.ml` | Cyclesim directed tests and 56 seeded model co-simulations (1,500 random cycles and a start cycle per seed, including both `HAS_LCT` values) |
| `test/test_score_dsl.ml` | The examples are well formed and render exactly to `scores/*.score`; renderer precedence; checker diagnostics |
| `equiv/check_equiv.ys` | Yosys: `equiv_make md2_line md2_line_hc` → `equiv_simple -seq 5` → `equiv_induct -seq 5` → `equiv_status -assert` |
| `equiv/check_mutant.ys` | The same flow with a broken gold copy (`md2_line_mutant`). It must fail. |
| `equiv/md2_line.eqy` | EQY config (`[gold]`, `[gate]`, `[match *]`, `[strategy sby]` smtbmc/yices, depth 10) |
| `equiv/run_equiv.py` | Driver: `--self` / `--proxy` / `--gate PATH`, `--eqy`, `--log-dir`. Checks every expectation, including that all mutants are rejected. |
| `equiv/proxy/md2_line_hc_proxy.v` | Hand transcription of `md2_line.ml` (see above) |
| `scores/*.score`, `scores/check_scores.py` | Goldens and the Python validator (parse, check, codec comparison with `code/score/lib`) |

## Running

Linux (what CI does):

```sh
cd code/hardcaml
opam install ./hardcaml_metronome.opam --deps-only --with-test --yes
dune build && dune runtest
mkdir -p equiv/emitted && dune exec bin/emit_verilog.exe > equiv/emitted/md2_line_hc.v
dune exec bin/emit_scores.exe -- scores/out
(cd equiv && python run_equiv.py --gate emitted/md2_line_hc.v --eqy)
python ../../code/hardcaml/scores/check_scores.py scores/out     # from code/hardcaml; or pass the path from the root
```

Without OCaml, run from the repository root after putting OSS CAD Suite `bin` and `lib` on `PATH` on Windows.

```sh
python code/hardcaml/equiv/run_equiv.py --self --eqy --eqy-negative
python code/hardcaml/equiv/run_equiv.py --proxy --eqy
python code/hardcaml/scores/check_scores.py code/hardcaml/scores
```

EQY dispatches its partitions with `make`. The fallback uses EQY setup mode and invokes SBY directly for each
generated partition when `make` is unavailable. EQY v0.70 records the job verdict as a file named after it
(`md2_line/PASS`, `md2_line/FAIL`, or `md2_line/UNKNOWN` after `--setup`), not as `md2_line/status`. Each
partition's verdict is in `strategies/<partition>/sby/status`. A native run counts only when the exit code,
verdict file, logged `DONE (...)` line and every partition status agree. Any other combination fails the harness.

## How the equivalence is set up

* Yosys `equiv_make` pairs nets by name. Ports match by construction. The Hardcaml twin also names its internal
  registers `first`, `sc`, `w`, `sn`, `rem` and `snap_d`, and its main combinational nets, as in the Verilog.
  The harness normalizes the generated RTL names `g_lct.lct_st` and `g_lct.lct_q` to match the twin's flat state
  names. Outputs such as `lct_err` match by port name.
* Negative controls (`MUTANTS` in `run_equiv.py`) inject single behavioural bugs into a copy of the gold RTL: the
  TAPMISS clear bit, the window-wrap test, the move-versus-host precedence on RUN, the D28 start commit, the frz
  gating of HELD, follower SYNC clearing on wrap, an ignored TMMASK, and LCTERR clear overriding a new error.
  Each mutant must leave unproven `$equiv` cells. The EQY negative check requires a failing SBY assertion.
* The EQY configuration excludes configuration aliases such as `c_htap = cfg[230:229]` and aliases inside the
  LCT lookup block. This keeps those wires from becoming independent partition inputs. The LCT state and
  all top-level outputs remain match points. It also leaves the comparator `over` unmatched. Hardcaml emits
  `over = ~(n < eff_mod)`, and Yosys folds that inverter into the `nx` select mux, so the gate's `nx`, `hold`,
  `cross_k` and `next_k` cones bypass a cut at `over`. That gave false counterexamples in CI run 47983099211.
  Unmatching a net only enlarges the partitions that read it and never weakens the proof. The rules are
  gold-side only (`gold-nomatch`), because EQY pairs only identical names, and gate-side rules warned for names
  that the Hardcaml netlist does not carry.

## Hardcaml/OCaml notes for maintainers

* OCaml operator precedence: `&:`, `|:`, `==:`, `<:` and so on are all in the comparison class (left-associative,
  same level), `^:` binds tighter, and infix `--` binds tighter than all of them. The twin therefore names signals
  with the helper `named "x" (expr)` rather than `expr -- "x"`, and wraps each comparison operand that is not
  left-associatively safe in parentheses.
* Reset is plain logic (`if_ ~:(rst_n) [clear] [...]` in `Always`), not a `Reg_spec` clear. It is synchronous and
  active-low with the same priority as the Verilog `if (!rst_n)`.
* `mux sel list` repeats the last element for out-of-range selects. `th` (HTAP = 3 → T2) and `staged_n`
  (SYM_OP = 3 → XOR, Verilog `default`) rely on that.
