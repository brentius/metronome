import Metronome.E2E.Protocols.SpiTarget

/-!
# SPI-target instance: axioms and planted faults

Run: `lake env lean --run e2e/SpiTargetCheck.lean`

The real scenario on three half-periods is true; planted faults must make the checker false. `h = 4` is also
reported: the measured machine tolerates it (the declared minimum is `minhalf 8`), so it is *not* a fault; `h = 2`
is, and fails.
-/

open Metronome.E2E Metronome.E2E.Protocols.SpiTarget

#check (spi_target)
#print axioms spi_target

/-- Three half-periods spanning the declared range `8..20`. -/
def sampleParams : List Param := [⟨8, mainMosi⟩, ⟨12, mainMosi⟩, ⟨20, mainMosi⟩]

/-- The real scenario restricted to the sample. -/
def sample : Scenario Param := scenario.withParams sampleParams

/-- Wrong expectation: the last MISO byte is `0x08` instead of `0x07`. -/
def wrongBytes : Scenario Param :=
  { sample with
    okL := fun a s =>
      Expect.sampleAt (Expect.out 2) (fallOffsets a.half |>.map (fun c => pre.length + c)) s ==
        Expect.bitsMsb [0xA5, 0x3C, 0xE1, 0x08] }

/-- Wrong readback expectation: the host-read bytes are the complement of the MOSI bytes. -/
def wrongRead : Scenario Param :=
  { sample with
    okL := fun a s =>
      let misoOk :=
        Expect.sampleAt (Expect.out 2) (fallOffsets a.half |>.map (fun c => pre.length + c)) s ==
          Expect.bitsMsb misoBytes
      let readStart := pre.length + (body a).length - (Stim.hostRead 0x1100 4).length
      let readOk := Expect.hostRead readStart 4 s == a.mosi.map (fun x => x ^^^ 0xFF)
      misoOk && readOk }

/-- Stimulus fault: no doorbell, so the first MISO bit is never staged. -/
def noDoorbell : Scenario Param :=
  { sample with pre := Stim.boot SpiTargetImage.writes ++ Stim.idle 12 }

/-- Stimulus fault: the doorbell triggers thread 1 (`0x02`) instead of thread 0. -/
def wrongDoorbell : Scenario Param :=
  { sample with pre := Stim.boot SpiTargetImage.writes ++ Stim.write 0x2403 [0x02] ++ Stim.idle 12 }

/-- Below the declared minimum but still measured correct (`h = 4`). -/
def half4 : Scenario Param := scenario.withParams [⟨4, mainMosi⟩]

/-- Below the measured working range (`h = 2`): thread 0 is too late, the bits shift. -/
def half2 : Scenario Param := scenario.withParams [⟨2, mainMosi⟩]

def main : IO Unit := do
  IO.println s!"sample h=8,12,20       {sample.check startState machPinPremisesB2} (expect true)"
  IO.println s!"wrongBytes             {wrongBytes.check startState machPinPremisesB2} (expect false)"
  IO.println s!"wrongRead              {wrongRead.check startState machPinPremisesB2} (expect false)"
  IO.println s!"noDoorbell             {noDoorbell.check startState machPinPremisesB2} (expect false)"
  IO.println s!"wrongDoorbell          {wrongDoorbell.check startState machPinPremisesB2} (expect false)"
  IO.println s!"half 4 (below minhalf) {half4.check startState machPinPremisesB2} (measured true)"
  IO.println s!"half 2                 {half2.check startState machPinPremisesB2} (expect false)"
