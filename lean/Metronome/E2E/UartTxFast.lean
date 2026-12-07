import Metronome.E2E.UartTx
import Metronome.E2E.Fast

/-!
# The UART instance, checked with the fast checker (`Fast.lean`)

The same protocol as `Metronome.E2E.UartTx` (all 256 bytes of `uart_tx.mas`, 8N1 on O8 = `uo_out[2]`, loaded over
SPI from the machine start state `start`), with the two wastes removed:

* the premise checker is `machPinPremisesB2 : State → PinIn → State → Bool`, fed the next state that the pass has
  already computed (`machPinPremisesB2_eq` is `rfl` at `m' = Machine.step m pin`), so `Machine.step` runs **once** per
  cycle instead of twice;
* the 14,776-cycle shared prefix (reset pulse, the eight SPI transactions of the image, the idle gap and the three
  header bytes of the host write) is run **once** for all parameters, then each byte continues from the prefix end
  state through its 128-cycle data byte and the rest of the horizon.

`P = min preludeLen horizon` is the prefix length. `preludeLen` and `horizon` are `opaque`, so the `min` makes
`P ≤ horizon` and `P ≤ preludeLen` both kernel-provable (`Nat.min_le_right`, `Nat.min_le_left`) while still evaluating
to the full shared prefix (`preludeLen = 14776 < horizon = 23238`).

## Files

* `Fast.lean` — the generic checker (`machPinPremisesB2`, `pass2`, `pass2S`, `checkFactored`,
  `protocol_sound_factored`), kernel-checked, no `native_decide`.
* this file — the instance data (`preStim`, `P`, `specSlice`, `specAll`) and the *conditional* theorems: they take
  `checkFactored … = true` as a hypothesis and conclude the same statements as `UartTx.uart_tx_machine` /
  `UartTx.uart_tx_chip_ok`, with the real premise checker.
* `UartTxFastB0..B3.lean` — the durable 64-byte slices: one `native_decide` run each.
* `UartTxFastAll.lean` — the combining module: `check_all_fast` from the four slice facts by `checkFactored_all_eq`
  (kernel arithmetic only), and the discharged end-to-end theorems `uart_tx_machine_all` / `uart_tx_chip_all`.
-/

namespace Metronome.E2E

namespace UartTx

open Metronome.Machine Metronome.Machine.Util

/-! ## The shared prefix -/

/-- The shared prefix stimulus: the image load, the idle gap and the three header bytes of the host write. Only read
below `P`; past it the parameter's own data byte and tail take over. -/
def preStim : Nat → PinIn := fun n => preludeArr.getD n Spi.idlePin

/-- Length of the shared prefix: `preludeLen`, capped by the horizon so that `P ≤ horizon` is kernel-provable without
unfolding the `opaque` lengths. Evaluates to 14776. -/
def P : Nat := min preludeLen horizon

/-- Every parameter's stimulus is the shared prefix below `P`. -/
theorem stim_eq_preStim (b : Fin 256) : ∀ n, n < P → stim b n = preStim n := by
  intro n hn
  have hn' : n < preludeLen := Nat.lt_of_lt_of_le hn (Nat.min_le_left _ _)
  simp only [stim, preStim, hn', ite_true]

/-- The prefix ends at or before the horizon. -/
theorem P_le_N : P ≤ spec.N :=
  Nat.min_le_right _ _

/-! ## The conditional theorems -/

/-- **The UART transmitter on the machine spec, for every byte**, from the fast check: the 8N1 frame on the machine
trace and the next-state premise checker on every cycle. -/
theorem uart_tx_machine_fast
    (hcheck : spec.checkFactored start machPinPremisesB2 preStim P = true) (b : Fin 256) :
    spec.ok b (fun n => pinsAt start (stim b) n) = true ∧
      ∀ n, n < spec.N →
        machPinPremisesB2 (ChipCut.machineStateAt (stim b) start n) (stim b n)
          (Machine.step (ChipCut.machineStateAt (stim b) start n) (stim b n)) = true :=
  protocol_sound_factored spec start machPinPremisesB2 preStim P P_le_N
    (fun _ _ n hn => stim_eq_preStim _ n hn) hcheck b (mem_params b)

/-- **The same statement with the original one-argument premise checker** `machPinPremisesB` (`Fast.machPinPremisesB2_eq`
is `rfl`): exactly the conclusion of `UartTx.uart_tx_machine`. -/
theorem uart_tx_machine_all_of
    (hcheck : spec.checkFactored start machPinPremisesB2 preStim P = true) (b : Fin 256) :
    spec.ok b (fun n => pinsAt start (stim b) n) = true ∧
      ∀ n, n < spec.N →
        machPinPremisesB (ChipCut.machineStateAt (stim b) start n) (stim b n) = true :=
  uart_tx_machine_fast hcheck b

/-- **End to end on the chip, for every byte**, from the fast check: the cut's own `pinsOf` trace carries the frame. -/
theorem uart_tx_chip_all_of
    (hcheck : spec.checkFactored start machPinPremisesB2 preStim P = true) (tables : ChipCut.Tables)
    (b : Fin 256) :
    spec.okL b ((List.range spec.N).map fun n =>
      ChipCut.pinsOf (ChipCut.cutStateAt (stim b) (ChipCut.resetState ChipCut.Contents.init) n)) = true :=
  uart_tx_chip_ok_of tables b (uart_tx_machine_all_of hcheck b).1 (uart_tx_machine_all_of hcheck b).2

/-! ## Slicing the parameter space

The parameters of a slice are a `filter` of `List.finRange 256`, so they need no arithmetic proofs; the slice specs are
built from the same literal fields as `spec`, so `checkFactored` on a slice is `params.all` of the *same* body, and the
four slices combine by `List.all_append` in the kernel (no re-computation). -/

/-- The parameters of slice `k`: the 64 bytes with `val / 64 = k`. -/
def sliceParams (k : Nat) : List (Fin 256) := (List.finRange 256).filter (fun b => b.val / 64 = k)

/-- A protocol spec with the UART stimulus, horizon and predicate, and the given parameters. -/
def withParams (p : List (Fin 256)) : ProtocolSpec (Fin 256) where
  params := p
  stim := stim
  N := horizon
  okL := fun b samples => okL' b.val samples

/-- Slice `k` as a protocol spec: the same stimulus, predicate and horizon (a `with` update of `spec`, so the
projections are `spec`'s definitionally). -/
def specSlice (k : Nat) : ProtocolSpec (Fin 256) := { spec with params := sliceParams k }

/-- All 256 parameters, as the four slices in order. -/
def allParams : List (Fin 256) := sliceParams 0 ++ (sliceParams 1 ++ (sliceParams 2 ++ sliceParams 3))

/-- The whole parameter space as a slice-compatible spec (the same stimulus, predicate and horizon as `spec`). -/
def specAll : ProtocolSpec (Fin 256) := { spec with params := allParams }

section
set_option maxRecDepth 10000

/-- The four slices are the whole parameter space. -/
theorem allParams_eq_finRange : allParams = List.finRange 256 := by decide

end

/-- Every byte is in the concatenated parameter list. -/
theorem mem_allParams (b : Fin 256) : b ∈ allParams := by
  rw [allParams_eq_finRange]
  exact List.mem_finRange b

/-- **The factored check splits over the four slices** (kernel arithmetic on `List.all`, no evaluation of the
machine). -/
theorem checkFactored_all_eq :
    specAll.checkFactored start machPinPremisesB2 preStim P
      = ((specSlice 0).checkFactored start machPinPremisesB2 preStim P
        && ((specSlice 1).checkFactored start machPinPremisesB2 preStim P
          && ((specSlice 2).checkFactored start machPinPremisesB2 preStim P
            && (specSlice 3).checkFactored start machPinPremisesB2 preStim P))) := by
  simp only [ProtocolSpec.checkFactored_eq, specAll, specSlice, allParams]
  rw [List.all_append, List.all_append, List.all_append]

end UartTx

end Metronome.E2E
