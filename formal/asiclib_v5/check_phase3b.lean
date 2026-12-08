import MetronomeV5.Mod2
import MetronomeV5.Lct

/-! Evidence export, separate from the proofs. Run with `lake lean
check_phase3b.lean` and set `METRONOME_PHASE3B_RAW` to the output directory. -/

open Gen.TtUmBrentiusMetronome ASIClib MetronomeV5

def traceRow (i : Input) (o : Output) : String :=
  ",".intercalate <| [i.ui_in.toNat, i.uio_in.toNat, i.ena.toNat, i.rst_n.toNat,
    o.uo_out.toNat, o.uio_out.toNat, o.uio_oe.toNat].map toString

def saveTrace (dir : System.FilePath) (name : String) (n : Nat) (w : List Input)
    (tr : List Output) (ok : Bool) (started : Nat) : IO Unit := do
  unless w.length == n && tr.length == n && ok do
    throw <| IO.userError s!"{name}: input={w.length}, output={tr.length}, N={n}, ok={ok}"
  let elapsed ← IO.monoNanosNow
  let header := "ui_in,uio_in,ena,rst_n,uo_out,uio_out,uio_oe\n"
  IO.FS.writeFile (dir / s!"lean_{name}.csv") (header ++ String.join (List.zipWith
    (fun i o => traceRow i o ++ "\n") w tr))
  IO.println s!"{name}: cycles={n} ok={ok} run_us={(elapsed - started) / 1000}"

#eval show IO Unit from do
  let some raw ← IO.getEnv "METRONOME_PHASE3B_RAW"
    | throw <| IO.userError "Set METRONOME_PHASE3B_RAW to the evidence directory"
  let dir : System.FilePath := raw
  for selected in [false, true] do
    let t ← IO.monoNanosNow
    let sc := Mod2.scenario
    let w := sc.pre ++ sc.tail selected
    let (tr, _, _) := passL machine noPrem w init
    saveTrace dir (if selected then "mod2_on" else "mod2_off") sc.N w tr (sc.okL selected tr) t
  for stuffed in [true, false] do
    let t ← IO.monoNanosNow
    let sc := Lct.scenario
    let (preTrace, _, state) := passL system.toMachine noPrem sc.pre init
    let p := sc.peer stuffed
    let (samples, _, inputs) := loopRun system noPrem p (sc.N - sc.pre.length) p.init state
    let tr := preTrace ++ samples
    saveTrace dir (if stuffed then "lct_stuffed" else "lct_illegal") sc.N (sc.pre ++ inputs) tr
      (sc.okL stuffed tr) t
