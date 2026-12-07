import Metronome.E2E.UartTx

/-! Diagnostic: run the UART stimulus for one byte through the machine spec (interpreter) and print the O8 shape,
the predicate result and the premise conjunction. Not part of the library build.

Run from `lean/`: `lake env lean --run e2e/EvalTrace.lean`. -/

open Metronome.E2E Metronome.E2E.UartTx Metronome.Machine

def o8p (p : Pins) : Nat := (p.1 >>> 2) &&& 1

def fin256 (b : Nat) : Fin 256 := ⟨b % 256, Nat.mod_lt _ (by decide)⟩

/-- Indices `i` with `tr[i] ≠ tr[i+1]` (the first `n`), i.e. the transitions of the level list. -/
def transitions (tr : List Nat) (n : Nat) : List Nat :=
  ((List.range (tr.length - 1)).filter (fun i => tr.getD i 2 ≠ tr.getD (i + 1) 2)).take n

def report (b : Nat) : IO Unit := do
  let bb := fin256 b
  let r := pass machPinPremisesB (stim bb) horizon start
  let smp := r.1
  IO.println s!"byte 0x{b}: samples {smp.length}, horizon {horizon}, settle {settle}, prelude {preludeLen}"
  IO.println s!"  premises: {r.2.all id}, okL': {okL' b smp}"
  let after := smp.drop settle
  match (List.range maxWait).find? (fun j => o8p (after.getD j (0, 0, 0)) == 0) with
  | none => IO.println "  no start bit found"
  | some j =>
    IO.println s!"  first low {j} cycles after settle (t0 = {settle + j})"
    let tr := ((smp.drop (settle + j)).take 12000).map o8p
    let ts := transitions tr 12
    IO.println s!"  transitions: {ts}"
    IO.println s!"  durations: {ts.zip (ts.drop 1) |>.map (fun (a, c) => c - a)}"
    let levs := (List.range 10).map (fun i => tr.getD (((i * 2 + 1) * 3125) / 12) 2)
    IO.println s!"  levels sampled per bit: {levs}"
    IO.println s!"  level at t0: {tr.getD 0 2}"

def main : IO Unit := do
  report 0xA5
  report 0x00
  report 0xFF
  report 0x01
