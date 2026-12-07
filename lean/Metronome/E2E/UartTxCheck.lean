import Metronome.E2E.UartTx

/-!
# Discharged computations for the UART instance

`Metronome.E2E.UartTx` states the instance theorems with the single per-protocol obligation
`UartTx.spec.check UartTx.start prem = true` as a hypothesis. This file discharges:

* `check_sample` — four corner bytes, from the machine start state (reset pulse + the whole SPI image load), with the
  **real** machine-side premise checker `machPinPremisesB` on every cycle;
* `sample_machine` / `sample_chip_ok` — the resulting machine-level and cut-level statements for those four bytes.

Superseded for the all-256 result by `UartTxFastAll.lean` (factored checker in `Fast.lean`, real premise checker on
every byte). This module keeps the direct, unfactored path as an independent cross-check on four bytes. The earlier
`UartTxCheckB0..B3` slices (trivial premise checker, interpreter-speed) were removed on 2026-11-27 once
`precompileModules` made the factored all-256 check take ~45 s. Timings: `data/raw/lean_e2e_uart_20261126/` and
`data/raw/lean_e2e_fast_20261126/`.
-/

namespace Metronome.E2E

namespace UartTx

open Metronome.Machine

/-- The trivial premise checker, for the wide output-predicate runs. -/
def premTrue : Machine.State → PinIn → Bool := fun _ _ => true

/-- Four corner bytes (all-low, all-high, alternating, a nibble) as the parameter space. -/
def specSample : ProtocolSpec (Fin 256) :=
  { spec with
    params := [⟨0x00, by decide⟩, ⟨0xFF, by decide⟩, ⟨0xA5, by decide⟩, ⟨0x0F, by decide⟩] }

/-- The four-byte sample passes the whole check, premises included. -/
theorem check_sample : specSample.check start machPinPremisesB = true := by native_decide

/-- The four sample bytes: frame on the machine trace and the machine-side premises on every cycle. -/
theorem sample_machine (b : Fin 256) (hb : b ∈ specSample.params) :
    spec.ok b (fun n => pinsAt start (stim b) n) = true ∧
      ∀ n, n < spec.N → machPinPremisesB (ChipCut.machineStateAt (stim b) start n) (stim b n) = true :=
  protocol_sound_machine specSample start machPinPremisesB check_sample b hb

/-- The four sample bytes, end to end on the chip (owner B's `chip_pins_upto` composed with the frame). -/
theorem sample_chip_ok (tables : ChipCut.Tables) (b : Fin 256) (hb : b ∈ specSample.params) :
    spec.okL b ((List.range spec.N).map fun n =>
      ChipCut.pinsOf (ChipCut.cutStateAt (stim b) (ChipCut.resetState ChipCut.Contents.init) n)) = true :=
  uart_tx_chip_ok_of tables b (sample_machine b hb).1 (sample_machine b hb).2

end UartTx

end Metronome.E2E
