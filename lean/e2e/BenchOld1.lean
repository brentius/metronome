import Metronome.E2E.UartTxFast

/-!
Timing probe: one byte (0xA5) through the *old* checker (`pass`, next state recomputed inside the premise checker).
Used only for the before/after measurement, not part of the library build.
-/

open Metronome.E2E Metronome.E2E.UartTx Metronome.Machine

/-- One byte for the timing probe. -/
def spec1 : ProtocolSpec (Fin 256) := UartTx.withParams [⟨0xA5, by decide⟩]

theorem check1 : spec1.check UartTx.start machPinPremisesB = true := by
  native_decide
