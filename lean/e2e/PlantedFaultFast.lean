import Metronome.E2E.UartTxFast

/-!
# Planted fault through the factored checker

Not part of the library build: `lake env lean e2e/PlantedFaultFast.lean`. A single byte (0xA5) is transmitted but the
predicate expects 0xA6: the factored check must return `false` (so `check_all_fast` is not vacuously true).
-/

open Metronome.E2E Metronome.E2E.UartTx Metronome.Machine

/-- The 0xA5 stimulus with the predicate of 0xA6. -/
def specWrong : ProtocolSpec (Fin 256) :=
  { spec with
    params := [⟨0xA5, by decide⟩]
    okL := fun _ samples => okL' 0xA6 samples }

/-- The wrong expectation is rejected (one byte, factored checker, real premise checker). -/
theorem checkWrong : specWrong.checkFactored start machPinPremisesB2 preStim P = false := by
  native_decide
