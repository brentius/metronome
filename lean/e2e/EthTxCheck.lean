import Metronome.E2E.Protocols.EthTx

/-!
# Ethernet TX framework check

Discharged computation behind `Metronome.E2E.Protocols.EthTx.eth_tx`, plus planted faults that the same checker must
reject. Run: `lake env lean --run e2e/EthTxCheck.lean` (from `lean/`).

The four planted-fault scenarios share `pre`, `body` and `N` with the real scenario, so their next-state premise bits
are the sample's premise bits, which the first line shows are all true: a `false` below is an `okL` failure, not a
premise failure.
-/

open Metronome.E2E Metronome.E2E.Protocols.EthTx
open Metronome.Machine

#print axioms eth_tx

/-- Four sample payloads: all-zero, alternating, the image's SFD and all-one data. -/
def sample : Scenario (Fin 256) :=
  scenario.withParams [(0x00 : Fin 256), (0x55 : Fin 256), (0xD5 : Fin 256), (0xFF : Fin 256)]

/-- `scenario.okL` with a replacement waveform. -/
def okLOf (w : List Nat → Nat → Nat) (b : Fin 256) (samples : List Pins) : Bool :=
  let bits := Expect.bitsLsb (payload b)
  let rec go (n : Nat) : List Pins → Bool
    | [] => true
    | s :: ss =>
      (Expect.uioOut 0 s == w bits n &&
        Expect.uioOe 0 s == (if n < oeHigh then 0 else 1)) && go (n + 1) ss
  go 0 samples

/-- Planted fault 1: expect the frame of the next payload byte. -/
def wrongPayload : Scenario (Fin 256) :=
  { sample with okL := fun b s => scenario.okL (b + 1) s }

/-- Planted fault 2: Manchester polarity inverted (the complement of every frame level). -/
def invertedPolarity : Scenario (Fin 256) :=
  { sample with okL := okLOf fun bits n => if n < cell0 then 0 else (wave bits n) ^^^ 1 }

/-- Planted fault 3: a seven-cycle bit cell split 3/4 at the tap, instead of six cycles split 3/3. -/
def cellLength7 : Scenario (Fin 256) :=
  { sample with
    okL := okLOf fun bits n =>
      if n < cell0 then 0
      else
        let j := n - cell0
        let cell := j / 7
        let bit := if cell < 2 then 0 else bits.getD (cell - 2) 0
        bit ^^^ (if j % 7 < 3 then 0 else 1) }

def main : IO Unit := do
  IO.println s!"sample           {sample.check startState machPinPremisesB2} (expect true)"
  IO.println s!"wrongPayload     {wrongPayload.check startState machPinPremisesB2} (expect false)"
  IO.println s!"invertedPolarity {invertedPolarity.check startState machPinPremisesB2} (expect false)"
  IO.println s!"cellLength7      {cellLength7.check startState machPinPremisesB2} (expect false)"
