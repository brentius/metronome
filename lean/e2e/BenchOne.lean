import Metronome.E2E.UartTx

/-! Timing probe: the same checker as `UartTx.spec` but with one parameter, so the cost of one compiled run can be
measured. Not part of the library build: `lake env lean e2e/BenchOne.lean` from `lean/`. -/

open Metronome.E2E Metronome.E2E.UartTx

def specOne : ProtocolSpec (Fin 256) := { spec with params := [⟨0xA5, by decide⟩] }

theorem one : specOne.check start machPinPremisesB = true := by native_decide
