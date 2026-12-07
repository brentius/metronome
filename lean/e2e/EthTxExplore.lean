import Metronome.E2E.Kit
import Metronome.E2E.Images.EthTx

/-! Timing exploration for the Ethernet Manchester transmitter (`code/host2/examples/eth_tx.mas`).

Runs `passL machPinPremisesB2` from `startState` over the image load waveform plus `tailLen` idle cycles and prints
O0 = `uio_out[0]` and `uio_oe[0]` as run-length groups, plus the end state's stream/thread status.

Run: `lake env lean --run e2e/EthTxExplore.lean` (from `lean/`).
-/

open Metronome.E2E Metronome.Machine

/-- O0 and OE of a pin sample. -/
def o0 (p : Pins) : Nat := Expect.uioOut 0 p
def oe0 (p : Pins) : Nat := Expect.uioOe 0 p

def main (args : List String) : IO Unit := do
  let tailLen := (args.head? >>= String.toNat?).getD 800
  let pre := Stim.boot EthTxImage.writes ++ Stim.idle tailLen
  IO.println s!"# waveform length {pre.length}"
  let r := passL machPinPremisesB2 pre startState
  IO.println s!"# premises all true: {r.2.1.all id}"
  IO.println s!"# final pins (uo,uio,oe): {r.1.getLast?}"
  let ps := r.1
  let mut prevO := 0
  let mut prevE := 0
  let mut runStart := 0
  let mut i := 0
  let mut lines : Array String := #[]
  for p in ps do
    let o := o0 p
    let e := oe0 p
    if o != prevO || e != prevE then
      if i != 0 then
        lines := lines.push s!"[{runStart}..{i-1}] ({i-runStart} cyc) O0={prevO} OE={prevE}"
      runStart := i
      prevO := o
      prevE := e
    i := i + 1
  lines := lines.push s!"[{runStart}..{i-1}] ({i-runStart} cyc) O0={prevO} OE={prevE}"
  for l in lines do
    IO.println l
  IO.println s!"# total cycles {i}"
