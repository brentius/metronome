import Metronome.E2E.UartTxFast

/-! Timing probe: one byte (0xA5) through the old checker with the trivial premise checker. -/

open Metronome.E2E Metronome.E2E.UartTx Metronome.Machine

/-- One byte for the timing probe. -/
def spec1 : ProtocolSpec (Fin 256) := UartTx.withParams [⟨0xA5, by decide⟩]

theorem check1 : spec1.check UartTx.start (fun _ _ => true) = true := by
  native_decide
