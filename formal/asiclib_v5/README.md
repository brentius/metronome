# Metronome v5 on ASIClib

The Lean model of the v5 RTL supports bounded pin-level proofs for TMMASK (Phase 3A),
MOD2 and line coding (Phase 3B). It is generated from the Option B `md2_line.v`
(precomputed tap-vs-modulus compares; `md2_line.v` SHA-256 `bac2b9e1…cb243`) on top of
`b48b735`. The [model manifest](lean/MetronomeV5/Model.manifest.json) records source
SHA-256 `ac5f7213…a73abc`. Both phases were re-proved on this model on 2026-12-08, and
the Python cross-checks matched exactly. The reports and raw evidence are in the
Git-ignored evidence tree. [Phase 3A report](../../data/processed/asiclib_v5_20261208/report.md),
[Phase 3B report and Option B regeneration](../../data/processed/asiclib_v5_phase3b_20261208/report.md),
[Option B raw evidence](../../data/raw/asiclib_v5_optb_20261208/).

| File | What |
|---|---|
| [metronome_v5.toml](metronome_v5.toml) | ASIClib design: `tt_um_brentius_metronome` from `../../src/*.v`, simulation view, `cfg_lgcp_beh` as a clock gate (same view as ASIClib's v4 client) |
| [asiclib_v5.py](asiclib_v5.py) | Runs the local ASIClib CLI with one elaboration fix: also clear the *cell* attribute `keep_hierarchy` on the 11 `md2_freeze_ff` instances (ASIClib clears only the module attribute) |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json) | Lake fetches [ASIClib on GitHub](https://github.com/brentius/asiclib.git) at `2cc9169` into `.lake/packages/asiclib` |
| [lean/MetronomeV5/Model.lean](lean/MetronomeV5/Model.lean) | **Generated**, do not edit (`asiclib gen`; manifest alongside) |
| [lean/MetronomeV5/Tmmask.lean](lean/MetronomeV5/Tmmask.lean) | TMMASK scenario: pin waveform from SPI primitives, MISO decoder, spec |
| [lean/MetronomeV5/TmmaskProof.lean](lean/MetronomeV5/TmmaskProof.lean) | `check_ok` (`native_decide`), `tmmask_rtl`, `tmmask_end_to_end` |
| [lean/MetronomeV5/Axioms.lean](lean/MetronomeV5/Axioms.lean) | Phase 3A axiom audit |
| [lean/MetronomeV5/Check.lean](lean/MetronomeV5/Check.lean) | Diagnostics: writes the stimulus as hex, prints the decoded reads and run time |
| [crosscheck_stimulus.py](crosscheck_stimulus.py) | Requires the Lean stimulus to equal the Python harness's, cycle for cycle |
| [lean/MetronomeV5/Mod2Proof.lean](lean/MetronomeV5/Mod2Proof.lean) | Phase 3B proof of symbol-dependent pulse lengths with the MOD2 selector enabled and disabled |
| [lean/MetronomeV5/LctProof.lean](lean/MetronomeV5/LctProof.lean) | Phase 3B proofs of stuffed and illegal NRZI loopback waveforms, RX bytes and LCTERR readback |
| [lean/MetronomeV5/Phase3BAxioms.lean](lean/MetronomeV5/Phase3BAxioms.lean) | MOD2 and LCT axiom audit |
| [check_phase3b.lean](check_phase3b.lean), [crosscheck_phase3b.py](crosscheck_phase3b.py) | Export the four Phase 3B pin traces and compare every row with the Python reference model |
| [measure.ps1](measure.ps1) | Wall time and sampled working set of a build |

## Replay from a fresh checkout

Install Git, Elan and a native C toolchain for Lean. The [toolchain file](lean-toolchain)
selects Lean 4.35.0. Lake fetches the pinned dependency and builds both proof phases
from the committed generated model. The Python cross-checks use Python 3.12 or later.
Phase 3A imports the pytest harness, so install `pytest` for that check.

From the repository root, PowerShell:

```powershell
$phase3a = 'data/raw/asiclib_v5_20261208'
$phase3b = 'data/raw/asiclib_v5_phase3b_20261208'
New-Item -ItemType Directory -Force -Path $phase3a, $phase3b | Out-Null
$env:METRONOME_PHASE3B_RAW = (Resolve-Path $phase3b).Path

Push-Location formal/asiclib_v5
try {
    lake build MetronomeV5 MetronomeV5.Axioms MetronomeV5.Phase3BAxioms
    if ($LASTEXITCODE -ne 0) { throw 'Lean proof build failed' }
    lake build MetronomeV5.Check
    if ($LASTEXITCODE -ne 0) { throw 'Phase 3A stimulus export failed' }
    lake lean check_phase3b.lean
    if ($LASTEXITCODE -ne 0) { throw 'Phase 3B trace export failed' }
} finally {
    Pop-Location
}
python formal/asiclib_v5/crosscheck_stimulus.py
if ($LASTEXITCODE -ne 0) { throw 'Phase 3A Python cross-check failed' }
python formal/asiclib_v5/crosscheck_phase3b.py --raw-dir $phase3b
```

## Regenerate the model

With Yosys on `PATH`, use the ASIClib checkout fetched by Lake as the generator's
frontend. The [model manifest](lean/MetronomeV5/Model.manifest.json) records the source
SHA-256 and the Yosys script for byte-for-byte regeneration with the same sources and tools.

```powershell
$env:ASICLIB_ROOT = (Resolve-Path formal/asiclib_v5/.lake/packages/asiclib).Path
python formal/asiclib_v5/asiclib_v5.py gen formal/asiclib_v5/metronome_v5.toml `
  -o formal/asiclib_v5/lean/MetronomeV5/Model.lean --workdir data/raw/asiclib_v5_optb_20261208/gen
```

`lake build MetronomeV5.Check` and `crosscheck_stimulus.py` write fixed paths under
`data/raw/asiclib_v5_20261208/`. To keep that Phase 3A baseline unchanged, the Option B
run backed it up first, copied the new stimulus out, then restored it. It ran the Python
check through `data/raw/asiclib_v5_optb_20261208/run_crosscheck_stimulus_optb.py`, which
only redirects the script's `RAW` directory. `asiclib rtl-equiv` does not cover this
design. ASIClib `2cc9169` reports `SKIPPED (memories)` because of its precheck on SRAM
arrays. Clock gates are also unsupported.
