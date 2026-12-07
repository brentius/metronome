import Metronome.E2E.UartTxFast

/-!
# Timing probe: 4 bytes through the factored checker with the real next-state premise checker

Not part of the library build: `lake env lean e2e/BenchFast4.lean`. Four bytes (0x00, 0xFF, 0xA5, 0x0F) from the
machine start state: the 14,776-cycle shared prefix once, then 4 × 7,941 tail cycles with `machPinPremisesB2`.
-/

open Metronome.E2E Metronome.E2E.UartTx Metronome.Machine

/-- Four corner bytes for the timing probe. -/
def spec4 : ProtocolSpec (Fin 256) :=
  UartTx.withParams [⟨0x00, by decide⟩, ⟨0xFF, by decide⟩, ⟨0xA5, by decide⟩, ⟨0x0F, by decide⟩]

theorem check4 : spec4.checkFactored UartTx.start machPinPremisesB2 UartTx.preStim UartTx.P = true := by
  native_decide
