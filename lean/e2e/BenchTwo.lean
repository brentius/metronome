import Metronome.E2E.UartTx

/-! Timing probe: two parameters (1 vs 2 separates compilation cost from per-run cost). -/

open Metronome.E2E Metronome.E2E.UartTx

def specTwo : ProtocolSpec (Fin 256) :=
  { spec with params := [⟨0xA5, by decide⟩, ⟨0x3C, by decide⟩] }

theorem two : specTwo.check start machPinPremisesB = true := by native_decide
