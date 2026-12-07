import Metronome.E2E.UartTxFastB0
import Metronome.E2E.UartTxFastB1
import Metronome.E2E.UartTxFastB2
import Metronome.E2E.UartTxFastB3
import Metronome.E2E.Chip

/-!
# The UART instance, discharged for all 256 bytes with the real premise checker

The four durable 64-byte slices (`UartTxFastB0..B3`, one `native_decide` run each) are combined here by
`checkFactored_all_eq` + `List.all_append`: the combination is kernel arithmetic on `Bool` (no evaluation of the
machine), so this module builds in seconds once the slices are in the build cache.

`check_all_fast` is the whole 256-byte check with `machPinPremisesB2`; `uart_tx_machine_all`, `uart_tx_premises_all`
and `uart_tx_chip_all` are the discharged theorems: the same statements as `UartTx.uart_tx_machine`,
`UartTx.uart_tx_premises` and `UartTx.uart_tx_chip_ok` without their `hcheck` hypothesis.
-/

namespace Metronome.E2E

namespace UartTx

/-- **The whole 256-byte check passes**, with the real next-state premise checker, composed from the four slices. -/
theorem check_all_fast : specAll.checkFactored start machPinPremisesB2 preStim P = true := by
  rw [checkFactored_all_eq, checkSliceFast0, checkSliceFast1, checkSliceFast2, checkSliceFast3]
  rfl

/-- The same fact on `spec` itself (`specAll` is `spec` with the parameters written as the four slices). -/
theorem check_all_fast_spec : spec.checkFactored start machPinPremisesB2 preStim P = true := by
  rw [show spec.checkFactored start machPinPremisesB2 preStim P
      = specAll.checkFactored start machPinPremisesB2 preStim P from by
    simp only [ProtocolSpec.checkFactored, spec, specAll, allParams_eq_finRange], check_all_fast]

/-- **The UART transmitter, on the machine spec, for every byte** — `UartTx.uart_tx_machine` without its hypothesis:
the 8N1 frame on the pin trace from `start` under `stim b`, and the real premise checker on every cycle. -/
theorem uart_tx_machine_all (b : Fin 256) :
    spec.ok b (fun n => pinsAt start (stim b) n) = true ∧
      ∀ n, n < spec.N →
        machPinPremisesB (ChipCut.machineStateAt (stim b) start n) (stim b n) = true :=
  uart_tx_machine_all_of check_all_fast_spec b

/-- **The machine-side pin premises in Prop form** for every byte (what `chip_pins_upto` consumes). -/
theorem uart_tx_premises_all (b : Fin 256) :
    ∀ n, n < spec.N → MachPinPremises (ChipCut.machineStateAt (stim b) start n) (stim b n) :=
  fun n hn => machPinPremisesB_sound _ _ ((uart_tx_machine_all b).2 n hn)

/-- **End to end on the chip for every byte** — `UartTx.uart_tx_chip_ok` without its hypothesis: the cut's own
`pinsOf` trace carries the 8N1 frame of `b`. -/
theorem uart_tx_chip_all (tables : ChipCut.Tables) (b : Fin 256) :
    spec.okL b ((List.range spec.N).map fun n =>
      ChipCut.pinsOf (ChipCut.cutStateAt (stim b) (ChipCut.resetState ChipCut.Contents.init) n)) = true :=
  -- the generic composition `protocol_chip`, instantiated: the per-protocol obligations are the prefix lemmas and
  -- the one computation `check_all_fast_spec`
  protocol_chip spec ChipCut.Contents.init tables start_initial preStim P P_le_N
    (fun a _ n hn => stim_eq_preStim a n hn) check_all_fast_spec b (mem_params b)

end UartTx

end Metronome.E2E
