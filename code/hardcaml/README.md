# Hardcaml twin of `md2_line` and the `.score` OCaml DSL

This directory contains two things:

1. **`Md2_line`**: a Hardcaml re-implementation of the Metronome line block `src/md2_line.v`. It covers the beat
   generator, hold/stretch, follower re-alignment, three taps with FIRED/TAPMISS, capture/snapshot/LUT input symbol,
   and the staged/committed output symbol with the D28 start commit. It is meant to match the Verilog port for port
   and cycle for cycle. Formal equivalence against the hand-written RTL (Yosys `equiv_*` and EQY) checks that, and a
   set of mutants acts as negative controls.
2. **`Score_dsl`**: a small typed OCaml DSL that builds Metronome `.score` protocol specifications and renders them
   as text the Python reference (`code/score`) accepts. It ships with examples for UART 8N1, SPI mode 0 and HDLC.

## Status (2026-12-07, branch `metronome-v4.0`, baseline `1b9257d`)

| Item | Status |
|---|---|
| OCaml / Hardcaml sources (`lib/`, `bin/`, `test/`) | **Authored and statically audited only.** OCaml is not installed on the authoring machine (Windows, no opam/WSL), so nothing here has been compiled or run yet. **Pending Linux CI** (`.github/workflows/hardcaml.yaml`, job `hardcaml`). |
| Hardcaml output ≡ `src/md2_line.v` | **Pending Linux CI.** Not proven yet. |
| Yosys/EQY harness (`equiv/`) | **Run locally** (Yosys and EQY from OSS CAD Suite 20261022): `src/md2_line.v` against a renamed copy of itself, plus 6 mutants that must be rejected. See `data/processed/hardcaml_20261207/report.md`. |
| Proxy gate (`equiv/proxy/`) | Hand transcription of `lib/md2_line.ml` into Hardcaml-style Verilog, checked locally against `src/md2_line.v`. This checks the logic as written in OCaml, but it is **not** Hardcaml output. |
| `.score` goldens (`scores/*.score`) | **Run locally**: each one parses, passes `score.check`, encodes to a bus identical to `code/score/lib/<name>.score` and decodes to the same events. Whether the OCaml renderer reproduces them byte for byte is **pending CI** (`test_score_dsl`, plus `diff` in CI). |

## Layout

| Path | Contents |
|---|---|
| `dune-project`, `hardcaml_metronome.opam` | dune 3.11 project. Dependencies: OCaml >= 5.1, `hardcaml`/`ppx_hardcaml`/`base`/`stdio` v0.17.x, `alcotest` (tests). |
| `lib/md2_line.ml{,i}` | `Map` (the `HO_LINE_*` offsets), `Line_cfg` (builds the 256-bit `cfg`), `I`/`O` interfaces, `create`, `circuit` |
| `lib/score_dsl.ml{,i}` | The DSL: wires, clock modes, symbols, recognisers, bit coding, CRCs, grammar, aborts, params; `check`, `to_string` |
| `lib/score_examples.ml` | `uart_8n1`, `spi_mode0`, `hdlc` written in the DSL |
| `bin/emit_verilog.ml` | `dune exec bin/emit_verilog.exe [-- -name NAME]` prints Verilog (default module `md2_line_hc`) |
| `bin/emit_scores.ml` | `dune exec bin/emit_scores.exe -- OUTDIR` writes the example `.score` files |
| `test/test_md2_line.ml` | Cyclesim: 9 directed tests, plus a directed replay and 40 x 1500-cycle random co-simulations against an integer port of `sim/reference/metronome2/line.py` |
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

Without OCaml (the harness and the goldens only; Windows needs OSS CAD Suite `bin` and `lib` on `PATH`, and Git Bash
for EQY):

```sh
cd code/hardcaml/equiv
python run_equiv.py --self  --eqy     # harness smoke check plus negative controls
python run_equiv.py --proxy --eqy     # the OCaml logic, via the hand transcription
python ../scores/check_scores.py ../scores
```

EQY dispatches its partitions with `make`. Where `make` is missing (native Windows), `run_equiv.py` runs each
generated `strategies/*/sby/run.sh` with bash instead, and reads its `status` file.

## How the equivalence is set up

* Yosys `equiv_make` pairs nets by name. Ports match by construction. The Hardcaml twin also names its internal
  registers `first`, `sc`, `w`, `sn` and `rem`, and its main combinational nets (`edg`, `accept`, `nx`, `hold`,
  `ph_f`, `staged_n`, `w_next`, ...), exactly as in the Verilog. Because the state is correlated, `equiv_induct`
  can close the induction. Registers that drive ports are left unnamed (Hardcaml names them after the port, and
  Yosys merges the alias).
* Negative controls (`MUTANTS` in `run_equiv.py`) inject single behavioural bugs into a copy of the gold RTL: the
  TAPMISS clear bit, the window-wrap test, the move-versus-host precedence on RUN, the D28 start commit, the frz
  gating of HELD, and follower SYNC clearing on wrap. Each mutant must leave unproven `$equiv` cells. A read or
  elaboration error does not count as a rejection.
* EQY: the `c_*` configuration fields and `tk[]` are kept out of name matching. They only alias bits of `cfg`, and
  several name the same bit (`c_htap = c_hold[6:5]`). Matching them made EQY cut one alias as a free partition input
  while the other side read the other alias, which produced 6 false mismatches when `src/md2_line.v` was checked
  against itself (`data/raw/hardcaml_20261207/self_eqy_partitions_first_run.log`).

## Hardcaml/OCaml notes for maintainers

* OCaml operator precedence: `&:`, `|:`, `==:`, `<:` and so on are all in the comparison class (left-associative,
  same level), `^:` binds tighter, and infix `--` binds tighter than all of them. The twin therefore names signals
  with the helper `named "x" (expr)` rather than `expr -- "x"`, and wraps each comparison operand that is not
  left-associatively safe in parentheses.
* Reset is plain logic (`if_ ~:(rst_n) [clear] [...]` in `Always`), not a `Reg_spec` clear. It is synchronous and
  active-low with the same priority as the Verilog `if (!rst_n)`.
* `mux sel list` repeats the last element for out-of-range selects. `th` (HTAP = 3 → T2) and `staged_n`
  (SYM_OP = 3 → XOR, Verilog `default`) rely on that.
* API assumptions to confirm in CI (Hardcaml v0.17): `Always.Variable.reg spec ~enable ~width`,
  `Reg_spec.create ~clock ()`, the `.:[hi, lo]` / `.:(i)` selectors, positional `uresize`, `Bits.of_int ~width`,
  `Cyclesim.outputs ~clock_edge:Side.Before`, `Rtl.print Verilog`, `[@@deriving hardcaml]` in `.mli` signatures.
