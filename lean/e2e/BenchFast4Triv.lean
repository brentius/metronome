import Metronome.E2E.UartTxFast

/-!
# Timing probe: 4 bytes through the factored checker with a trivial premise checker

Not part of the library build: `lake env lean e2e/BenchFast4Triv.lean`. Same four bytes as `BenchFast4.lean`, with
`prem2 := fun _ _ _ => true`: isolates the cost of `Machine.step` and the output predicate from the premise checker.
-/

open Metronome.E2E Metronome.E2E.UartTx Metronome.Machine

/-- The trivial next-state premise checker. -/
def prem3 : State → PinIn → State → Bool := fun _ _ _ => true

/-- Four corner bytes for the timing probe. -/
def spec4 : ProtocolSpec (Fin 256) :=
  UartTx.withParams [⟨0x00, by decide⟩, ⟨0xFF, by decide⟩, ⟨0xA5, by decide⟩, ⟨0x0F, by decide⟩]

theorem check4 : spec4.checkFactored UartTx.start prem3 UartTx.preStim UartTx.P = true := by
  native_decide
