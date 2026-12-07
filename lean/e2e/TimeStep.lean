import Metronome.E2E.UartTx

/-! Cost breakdown with the linear `pass`. -/

open Metronome.E2E Metronome.E2E.UartTx Metronome.Machine

def premTrue : State → PinIn → Bool := fun _ _ => true

def idleStim : Nat → PinIn := fun _ => Spi.idlePin

def timeIt (name : String) (f : Unit → Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let v := f ()
  let t1 ← IO.monoMsNow
  IO.println s!"{name}: {t1 - t0} ms ({v})"

def main : IO Unit := do
  let bb : Fin 256 := ⟨0xA5, by decide⟩
  timeIt "stim 22717 alone" (fun _ => (List.range horizon).foldl (fun a i => a + (stim bb i).ui.toNat) 0)
  timeIt "prelude getD 22717" (fun _ => (List.range horizon).foldl (fun a i => a + (preludeArr.getD i Spi.idlePin).ui.toNat) 0)
  timeIt "pass idle stim" (fun _ => (pass premTrue idleStim horizon 0 start).1.length)
  timeIt "pass real stim" (fun _ => (pass premTrue (stim bb) horizon 0 start).1.length)
  timeIt "pass real prem" (fun _ => (pass machPinPremisesB (stim bb) horizon 0 start).1.length)
  timeIt "okL real" (fun _ => if okL' 0xA5 (pass premTrue (stim bb) horizon 0 start).1 then 1 else 0)
