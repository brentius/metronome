import Metronome.Machine
import Metronome.ChipCut.Proof

/-!
# A generic soundness theorem for pin-level protocol checks

BOTS/PLANS/LEAN_E2E_PLAN.md layer 2. A `ProtocolSpec` is a finite parameter space (the bytes of a protocol, phases,
rates, ...), a pin stimulus for each parameter, a horizon `N`, and a decidable predicate on the machine's pin output
trace `pinsOut` over the first `N` cycles. `ProtocolSpec.check` evaluates, for every parameter, both the predicate and
a machine-side premise checker (`prem`, owner B's `machPinPremisesB` in `Metronome/E2E/Lift.lean`) on every cycle, by
running the executable machine spec `Machine.step` once per parameter from a given start state.

`protocol_sound_machine` says a passing check implies, for every parameter, the predicate on the true pin trace and
the Bool premises on every cycle. It is proved by unfolding the checker (no evaluation, no `native_decide`, no
`Lean.ofReduceBool`): the per-protocol obligation is the single computation `spec.check init prem = true`, which the
instances discharge by `native_decide`.

Soundness alone is not interesting without a meaningful `okL`; that is the instance's job (`UartTx.lean`), and the
price of a wrong predicate is that `check` returns `false`.
-/

namespace Metronome.E2E

open Metronome.Machine

/-- One cycle's pin outputs: `(uo_out, uio_out, uio_oe)` of `Machine.pinsOut` (§2, §8). -/
abbrev Pins := Nat × Nat × Nat

/-- The pin outputs at cycle `n` along the machine's trace from `init` under stimulus `stim`. -/
def pinsAt (init : Machine.State) (stim : Nat → PinIn) (n : Nat) : Pins :=
  pinsOut (ChipCut.machineStateAt stim init n)

/-- The first `N` pin samples of the trace, index = cycle. -/
def tracePins (init : Machine.State) (stim : Nat → PinIn) (N : Nat) : List Pins :=
  (List.range N).map (fun n => pinsAt init stim n)

/-- The stimulus from cycle `j` on: `(stimFrom stim j) i = stim (j + i)`. Each level is a fresh closure over the
original function (not nested), so a lookup costs one addition, not `j` closure calls. -/
def stimFrom (stim : Nat → PinIn) : Nat → Nat → PinIn
  | 0 => stim
  | j + 1 => fun i => stim (j + 1 + i)

/-- A single-pass run of the machine that returns the pin samples and the `prem` results of the cycles. It indexes
the original stimulus at the absolute cycle `j` (no per-cycle closures), so the cost is linear in the fuel. -/
def pass (prem : Machine.State → PinIn → Bool) (stim : Nat → PinIn) :
    Nat → Nat → Machine.State → List Pins × List Bool
  | 0, _, _ => ([], [])
  | k + 1, j, s =>
      let r := pass prem stim k (j + 1) (Machine.step s (stim j))
      (pinsOut s :: r.1, prem s (stim j) :: r.2)

/-- `stimFrom` at cycle 0 is the cycle `j` pin. -/
theorem stimFrom_zero_apply (stim : Nat → PinIn) (j : Nat) : (stimFrom stim j) 0 = stim j := by
  cases j with
  | zero => rfl
  | succ j => simp only [stimFrom]

/-- `stimFrom` one step on: cycle `m + 1` of `stimFrom stim j` is cycle `m` of `stimFrom stim (j + 1)`. -/
theorem stimFrom_succ_apply (stim : Nat → PinIn) (j m : Nat) :
    (stimFrom stim j) (m + 1) = (stimFrom stim (j + 1)) m := by
  cases j with
  | zero => simp only [stimFrom]; congr 1; omega
  | succ j => simp only [stimFrom]; congr 1; omega

/-- Stepping one cycle shifts the stimulus: the state after `m + 1` cycles of `stimFrom stim j` is the state after `m`
cycles of `stimFrom stim (j + 1)` from `Machine.step s (stim j)`. -/
theorem machineStateAt_shift (stim : Nat → PinIn) (j : Nat) (s : Machine.State) :
    ∀ m, ChipCut.machineStateAt (stimFrom stim j) s (m + 1)
      = ChipCut.machineStateAt (stimFrom stim (j + 1)) (Machine.step s (stim j)) m
  | 0 => by
    show Machine.step s ((stimFrom stim j) 0) = Machine.step s (stim j)
    rw [stimFrom_zero_apply]
  | m + 1 => by
    show Machine.step (ChipCut.machineStateAt (stimFrom stim j) s (m + 1)) ((stimFrom stim j) (m + 1))
      = Machine.step (ChipCut.machineStateAt (stimFrom stim (j + 1)) (Machine.step s (stim j)) m)
          ((stimFrom stim (j + 1)) m)
    rw [machineStateAt_shift stim j s m, stimFrom_succ_apply]

/-- `List.range (k+1)` under a map, in cons form with `m + 1` (not `Nat.succ`, so it matches state-shift lemmas). -/
theorem list_range_succ_map {β : Type} (f : Nat → β) (k : Nat) :
    (List.range (k + 1)).map f = f 0 :: (List.range k).map (fun m => f (m + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

/-- The samples of `pass` are the pin samples of the trace. -/
theorem pass_fst (prem : Machine.State → PinIn → Bool) (stim : Nat → PinIn) :
    ∀ (k j : Nat) (s : Machine.State),
      (pass prem stim k j s).1
        = (List.range k).map (fun m => pinsOut (ChipCut.machineStateAt (stimFrom stim j) s m))
  | 0, _, _ => rfl
  | k + 1, j, s => by
    simp only [pass]
    rw [pass_fst prem stim k (j + 1) (Machine.step s (stim j))]
    rw [list_range_succ_map]
    simp only [machineStateAt_shift]
    rfl

/-- The premise results of `pass` are `prem` on the trace. -/
theorem pass_snd (prem : Machine.State → PinIn → Bool) (stim : Nat → PinIn) :
    ∀ (k j : Nat) (s : Machine.State),
      (pass prem stim k j s).2
        = (List.range k).map
            (fun m => prem (ChipCut.machineStateAt (stimFrom stim j) s m) ((stimFrom stim j) m))
  | 0, _, _ => rfl
  | k + 1, j, s => by
    simp only [pass]
    rw [pass_snd prem stim k (j + 1) (Machine.step s (stim j))]
    rw [list_range_succ_map]
    simp only [machineStateAt_shift, stimFrom_succ_apply, stimFrom_zero_apply]
    rfl

/-- A protocol under check: finite parameters, a pin stimulus per parameter, a horizon and a decidable predicate on
the pin-output trace (of length `N`, index = cycle). -/
structure ProtocolSpec (α : Type) where
  /-- The finite parameter space (e.g. all 256 bytes). -/
  params : List α
  /-- The pin stimulus of one parameter: cycle index → pins driven that cycle. -/
  stim : α → Nat → PinIn
  /-- The horizon: cycles observed by the check. -/
  N : Nat
  /-- The decidable output predicate, on the pin-output trace of the first `N` cycles. -/
  okL : α → List Pins → Bool

namespace ProtocolSpec

/-- The predicate in function form: the trace samples `f 0, f 1, ...` up to `N - 1`. -/
def ok (spec : ProtocolSpec α) (a : α) (f : Nat → Pins) : Bool :=
  spec.okL a ((List.range spec.N).map f)

/-- Run every parameter from `init` under its stimulus, checking `okL` on the pin trace and `prem` on every cycle. -/
def check (spec : ProtocolSpec α) (init : Machine.State)
    (prem : Machine.State → PinIn → Bool) : Bool :=
  spec.params.all fun a =>
    let r := pass prem (spec.stim a) spec.N 0 init
    spec.okL a r.1 && r.2.all id

/-- `ok` on the pin function is `okL` on `tracePins`, definitionally. -/
theorem ok_pinsAt (spec : ProtocolSpec α) (init : Machine.State) (a : α) :
    spec.ok a (fun n => pinsAt init (spec.stim a) n)
      = spec.okL a (tracePins init (spec.stim a) spec.N) := rfl

/-- The checker, with each parameter's single run made explicit (definitionally). -/
theorem check_eq (spec : ProtocolSpec α) (init : Machine.State)
    (prem : Machine.State → PinIn → Bool) :
    spec.check init prem
      = spec.params.all (fun a =>
          spec.okL a (pass prem (spec.stim a) spec.N 0 init).1
            && (pass prem (spec.stim a) spec.N 0 init).2.all id) := rfl

end ProtocolSpec

/-- **Soundness of a protocol check, on the machine spec.** If `check` passes, then for every parameter the output
predicate holds on the machine's pin trace and the Bool premise checker holds on every cycle below the horizon. -/
theorem protocol_sound_machine {α : Type} (spec : ProtocolSpec α) (init : Machine.State)
    (prem : Machine.State → PinIn → Bool) (hcheck : spec.check init prem = true) :
    ∀ a ∈ spec.params,
      spec.ok a (fun n => pinsAt init (spec.stim a) n) = true ∧
        ∀ n, n < spec.N →
          prem (ChipCut.machineStateAt (spec.stim a) init n) ((spec.stim a) n) = true := by
  rw [ProtocolSpec.check_eq] at hcheck
  intro a ha
  obtain ⟨hok, hprem⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcheck a ha)
  have hpass : (pass prem (spec.stim a) spec.N 0 init).1 = tracePins init (spec.stim a) spec.N := by
    rw [pass_fst]
    rfl
  have hpsnd : (pass prem (spec.stim a) spec.N 0 init).2
      = (List.range spec.N).map
          (fun m => prem (ChipCut.machineStateAt (spec.stim a) init m) ((spec.stim a) m)) := by
    rw [pass_snd]
    rfl
  refine ⟨?_, ?_⟩
  · rw [ProtocolSpec.ok_pinsAt, ← hpass]
    exact hok
  · rw [hpsnd] at hprem
    intro n hn
    exact List.all_eq_true.mp hprem _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)

/-- **Soundness of a protocol check, in Prop form.** The premise checker is only known sound (owner B's
`machPinPremisesB_sound`), so this version takes the chip-side premise `P` and discharges it from the checker. -/
theorem protocol_sound_machine_prop {α : Type} (spec : ProtocolSpec α) (init : Machine.State)
    (prem : Machine.State → PinIn → Bool) (P : Machine.State → PinIn → Prop)
    (hprem : ∀ (s : Machine.State) (p : PinIn), prem s p = true → P s p)
    (hcheck : spec.check init prem = true) :
    ∀ a ∈ spec.params,
      spec.ok a (fun n => pinsAt init (spec.stim a) n) = true ∧
        ∀ n, n < spec.N → P (ChipCut.machineStateAt (spec.stim a) init n) ((spec.stim a) n) := by
  intro a ha
  obtain ⟨hok, hb⟩ := protocol_sound_machine spec init prem hcheck a ha
  exact ⟨hok, fun n hn => hprem _ _ (hb n hn)⟩

end Metronome.E2E
