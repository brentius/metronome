import MetronomeV5.Tmmask

/-!
# Diagnostics for the TMMASK scenario (not part of any proof)

Run with `lake build MetronomeV5.Check` (so the model runs compiled). Writes the
per-cycle stimulus of both TMMASK values as hex (for the cross-check against the
Python harness, `formal/asiclib_v5/crosscheck_stimulus.py`) and prints what the
checker decodes from MISO, with the wall time of each run.
-/

open Gen.TtUmBrentiusMetronome ASIClib MetronomeV5.Tmmask

def hexByte (n : Nat) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d.getD (n / 16 % 16) '0', d.getD (n % 16) '0']

def waveHex (w : List Input) : String :=
  let col (f : Input → Nat) := String.join (w.map fun i => hexByte (f i))
  col (·.ui_in.toNat) ++ "\n" ++ col (·.uio_in.toNat) ++ "\n" ++ col (·.rst_n.toNat) ++ "\n"

#eval show IO Unit from do
  let dir := "../../data/raw/asiclib_v5_20261208/"
  for m in [false, true] do
    let w := scenario.pre ++ scenario.tail m
    IO.FS.writeFile s!"{dir}lean_stimulus_tmmask{if m then 1 else 0}.hex" (waveHex w)
    let t0 ← IO.monoNanosNow
    let r0 := passL machine noPrem scenario.pre init
    let r := passL machine noPrem (scenario.tail m) r0.2.2
    let tr := r0.1 ++ r.1
    let o := observe tr
    let ok := scenario.okL m tr
    let t1 ← IO.monoNanosNow
    IO.println s!"tmmask={m} cycles={tr.length} N={scenario.N} okL={ok} statBefore={o.statBefore} ctrl={o.ctrl} statAfter={o.statAfter} oeQuiet={o.oeQuiet} seg6={segStart 6} seg7={segStart 7} seg9={segStart 9} run_ms={(t1 - t0) / 1000000}"
