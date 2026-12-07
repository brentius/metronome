import Metronome.E2E.UartTxFast

open Metronome.E2E Metronome.E2E.UartTx Metronome.Machine

-- The exact proof text of `check_all_fast`, with the four slice facts as hypotheses.
theorem probe_check_all
    (h0 : (specSlice 0).checkFactored start machPinPremisesB2 preStim P = true)
    (h1 : (specSlice 1).checkFactored start machPinPremisesB2 preStim P = true)
    (h2 : (specSlice 2).checkFactored start machPinPremisesB2 preStim P = true)
    (h3 : (specSlice 3).checkFactored start machPinPremisesB2 preStim P = true) :
    specAll.checkFactored start machPinPremisesB2 preStim P = true := by
  rw [checkFactored_all_eq, h0, h1, h2, h3]
  rfl

-- The exact proof text of `check_all_fast_spec`.
theorem probe_check_all_spec (hc : specAll.checkFactored start machPinPremisesB2 preStim P = true) :
    spec.checkFactored start machPinPremisesB2 preStim P = true := by
  rw [show spec.checkFactored start machPinPremisesB2 preStim P
      = specAll.checkFactored start machPinPremisesB2 preStim P from by
    simp only [ProtocolSpec.checkFactored, spec, specAll, allParams_eq_finRange], hc]

-- The exact proof text of `uart_tx_machine_all` / `uart_tx_premises_all` / `uart_tx_chip_all`.
theorem probe_machine_all
    (h : spec.checkFactored start machPinPremisesB2 preStim P = true) (b : Fin 256) :
    spec.ok b (fun n => pinsAt start (stim b) n) = true ∧
      ∀ n, n < spec.N →
        machPinPremisesB (Metronome.ChipCut.machineStateAt (stim b) start n) (stim b n) = true :=
  uart_tx_machine_all_of h b

theorem probe_premises_all
    (h : spec.checkFactored start machPinPremisesB2 preStim P = true) (b : Fin 256) :
    ∀ n, n < spec.N →
      MachPinPremises (Metronome.ChipCut.machineStateAt (stim b) start n) (stim b n) :=
  fun n hn => machPinPremisesB_sound _ _ ((probe_machine_all h b).2 n hn)

theorem probe_chip_all
    (h : spec.checkFactored start machPinPremisesB2 preStim P = true)
    (tables : Metronome.ChipCut.Tables) (b : Fin 256) :
    spec.okL b ((List.range spec.N).map fun n =>
      Metronome.ChipCut.pinsOf
        (Metronome.ChipCut.cutStateAt (stim b) (Metronome.ChipCut.resetState Metronome.ChipCut.Contents.init) n)) = true :=
  uart_tx_chip_all_of h tables b
