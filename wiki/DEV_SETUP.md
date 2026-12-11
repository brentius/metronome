# Developer setup

How to go from a fresh clone to a working development checkout. The judge-facing quickstart is in the
[README](../README.md#quickstart-for-judges). Everything in this file has been used on Windows 11 with Git Bash and
PowerShell. Linux works for the Python and Lean parts, and is required for the Hardcaml build.

## 1. Clone

```sh
git clone -c core.longpaths=true -b metronome-v5.0 https://github.com/brentius/metronome.git
cd metronome                     # metronome-v5.0 is the development branch; metronome-v4.0 is the frozen fallback line
```

`core.longpaths=true` matters on Windows: the archived CI runs under `data/raw/` have tracked paths of up to 129
characters, and without it checkout fails with "Filename too long" once the clone folder's own path is long.
Use Git for Windows with its default `core.autocrlf=true`. The SHA-256 digests in the README were recorded on a
checkout made that way (CRLF for `src/config.json`, LF for the Verilog files).

## 2. Tools

The scripts look for tools under `~/tools` (`%USERPROFILE%\tools` on Windows) unless an environment variable says
otherwise. Install only what the work in hand needs.

| Tool | Version used | Needed for | Location / override |
|---|---|---|---|
| Python | 3.12 | everything (`judge_replay.py --quick` needs nothing else) | on `PATH` |
| OSS CAD Suite (Yosys, Icarus, Verilator, cocotb, SBY, EQY, OpenOCD) | 2026-10-22 | RTL simulation, lockstep, formal, CDC, `--rtl`, `--openocd` | `~/tools/oss-cad-suite`, or `OSS_CAD_SUITE` |
| sigrok-cli | Windows installer build | `--sigrok` and `code/tests/sigrok` | `~/tools/sigrok-cli/sigrok-cli.exe`, or `SIGROK_CLI` |
| Lean 4 via elan | `leanprover/lean4:v4.35.0` (from `lean/lean-toolchain`) | `lean/` and `formal/asiclib_v5/` proofs | `~/.elan/bin` |
| OCaml >= 5.1, opam, dune 3.11 | Hardcaml v0.17 | `code/hardcaml/` (Linux or WSL; CI runs it in the `hardcaml` workflow) | on `PATH` |
| Tectonic | any recent | building `wiki/lean_methodology.pdf` | `~/tools/tectonic` |
| GitHub CLI (`gh`) | any recent | checking the TT `gds`/`test`/`docs` workflow runs | on `PATH` |

OSS CAD Suite comes from the [YosysHQ release page](https://github.com/YosysHQ/oss-cad-suite-build/releases)
(use the `2026-10-22` build to match the recorded evidence). Extract it so that `~/tools/oss-cad-suite/bin` exists.

Python packages:

```sh
pip install -r test/requirements.txt          # cocotb 2.0.1 and pytest, as the TT test workflow uses
pip install -r requirements.txt --extra-index-url https://download.pytorch.org/whl/cpu   # analysis notebooks and sizing studies
pip install websocket-client                  # only for code/flow/runpod/podctl.py
```

Put the OSS CAD Suite on `PATH` for the current shell:

```sh
source code/tools/env.sh       # Git Bash
. code\tools\env.ps1           # PowerShell
```

The physical flow (LibreLane/OpenROAD) does not run locally. Use the Tiny Tapeout `gds` workflow on GitHub, or the
RunPod flow pod described in `code/flow/runpod/`. `podctl.py` reads the pod id from `JSC_POD` and the Jupyter token
from `~/.jsc/jupyter_token`, which stays outside the repository.

## 3. Check the checkout

Run these in order and stop at the first failure. Each needs the tools of the row above it plus its own.

```sh
python code/host2/judge_replay.py --quick                   # Python only: 7/7 demos, about 2 minutes
python code/host2/judge_replay.py --demo direct_30m --rtl   # OSS CAD Suite: full-chip Icarus lockstep
python test/run_local.py                                    # Tiny Tapeout cocotb smoke test (`make -B` in test/ on Linux)
cd lean && lake build && cd ..                              # Lean proofs (first build downloads the toolchain)
```

## 4. What a clone does not contain

The `.gitignore` keeps these out of the public repository on purpose:

- Most of `data/` (raw and processed evidence; a few archived runs are tracked). Reports the README marks with ¹
  live there. Regenerable bulk (layout databases, compiled simulations) was pruned on 2026-12-11; the rule and a
  manifest are in `data/processed/raw_prune_20261211/` on the authoring machine.
- `build/` (scratch workspaces, PDK and vendor downloads, archived tarballs).
- Local planning records under `BOTS/`.
- Credentials (RunPod API key, Jupyter token).

Carry these over separately if the new checkout needs them; none are required to build or test.
