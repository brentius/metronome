import Metronome.E2E.UartTxFast

/-! Timing probe: one byte (0xA5) through the factored checker, trivial premise checker. -/

open Metronome.E2E Metronome.E2E.UartTx Metronome.Machine

/-- The trivial next-state premise checker. -/
def prem3 : State → PinIn → State → Bool := fun _ _ _ => true

/-- One byte for the timing probe. -/
def spec1 : ProtocolSpec (Fin 256) := UartTx.withParams [⟨0xA5, by decide⟩]

theorem check1 : spec1.checkFactored UartTx.start prem3 UartTx.preStim UartTx.P = true := by
  native_decide
