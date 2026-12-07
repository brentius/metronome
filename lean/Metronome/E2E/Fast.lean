import Metronome.E2E.Protocol
import Metronome.E2E.Lift

/-!
# Fast protocol checks: the next-state premise checker and a factored (shared-prefix) checker

Two wastes in `ProtocolSpec.check` (see `Protocol.lean` and `UartTx.lean`), both removed here without changing any
statement about the trace:

1. **The premise checker recomputes the next state.** `machPinPremisesB m pin` evaluates `Machine.step m pin` a
   second time (inside `machQuietB`, twice) although `pass` has just computed it. `machPinPremisesB2 m pin m'` takes
   that next state as an argument, and `machPinPremisesB2_eq` shows it is the same function at `m' = Machine.step m
   pin` (by `rfl`). `pass2` computes the step once per cycle and passes it both to the recursion and to `prem2`;
   `pass2_fst`/`pass2_snd` relate it to `pass`'s trace.

2. **Every parameter recomputes the shared prefix.** All parameters of a protocol usually share the stimulus for the
   first `P` cycles (reset, image load, idle). `checkFactored` runs that prefix once, collecting pins, premise bits and
   the end state (`pass2S`), then continues each parameter for `N - P` cycles *at the absolute cycle index `P`* (the
   existing `pass` already indexes the original stimulus absolutely). The agreement of the parameter's stimulus with
   the prefix is a `Prop` hypothesis (`hpre`), cheap to prove from the definition of `stim` (`min`-bounded `P` keeps
   it kernel-provable); it could equally be checked as a computation.

Soundness is by unfolding `checkFactored` (`protocol_sound_factored`), with the same conclusion as
`protocol_sound_machine`: for every parameter, the output predicate on the machine's pin trace and the premise
checker on every cycle below the horizon. No evaluation, no `native_decide`, no `sorry`.

## Key lemmas

* `machineStateAt_congr` — the trace at cycle `n` depends only on the stimulus below `n`;
* `machineStateAt_add` — `machineStateAt stim init (P + m) = machineStateAt (stimFrom stim P) (machineStateAt stim init
  P) m`;
* `pass2_eq_pass`, `pass2S_fst`, `pass2S_snd`, `pass2S_state` — the state-carrying pass splits into `pass` and the
  state recursion `runTo`;
* `range_map_split` — the horizon splits into prefix and tail.
-/

namespace Metronome.E2E

open Metronome.Machine
open Metronome.ChipCut.Discharge

/-! ## 1. The next-state premise checker -/

/-- `machQuietB` with the next state `m' = Machine.step m pin` passed in instead of recomputed. Same body otherwise,
so `machQuietB2 m pin (Machine.step m pin) k` is `machQuietB m pin k` definitionally. -/
def machQuietB2 (m : Machine.State) (_pin : PinIn) (m' : Machine.State) (k : Fin 2) : Bool :=
  ((m.streams[k].ld == false && m.streams[k].rq == false && m.streams[k].nv == false &&
      m.streams[k].pv == false && m'.streams[k].pv == false) ||
    (machMode m' k == machMode m k))

/-- The computable form of `MachPinPremises`, with the next state supplied by the caller. -/
def machPinPremisesB2 (m : Machine.State) (pin : PinIn) (m' : Machine.State) : Bool :=
  ((machCompleting m == false) || (m.host.ldV == false && (m.ramOwner == 4) == false)) &&
    (machQuietB2 m pin m' 0 && machQuietB2 m pin m' 1)

/-- **The next-state checker is the original checker** at `m' = Machine.step m pin` (definitionally). -/
theorem machPinPremisesB2_eq (m : Machine.State) (pin : PinIn) :
    machPinPremisesB m pin = machPinPremisesB2 m pin (Machine.step m pin) := rfl

/-- **`machPinPremisesB2` is sound** for the next state it was given. -/
theorem machPinPremisesB2_sound (m : Machine.State) (pin : PinIn) (m' : Machine.State)
    (h : machPinPremisesB2 m pin m' = true) (hm : m' = Machine.step m pin) :
    MachPinPremises m pin := by
  have h' : machPinPremisesB m pin = true := by
    rw [machPinPremisesB2_eq, ← hm]
    exact h
  exact machPinPremisesB_sound m pin h'

/-! ## 2. The state-carrying pass -/

/-- Like `pass`, but the state is computed once per cycle (as `s'`) and fed both to the recursion and to `prem2`.
The stimulus is indexed at the absolute cycle `j`, as in `pass`. -/
def pass2 (prem2 : Machine.State → PinIn → Machine.State → Bool) (stim : Nat → PinIn) :
    Nat → Nat → Machine.State → List Pins × List Bool
  | 0, _, _ => ([], [])
  | k + 1, j, s =>
      let s' := Machine.step s (stim j)
      let r := pass2 prem2 stim k (j + 1) s'
      (pinsOut s :: r.1, prem2 s (stim j) s' :: r.2)

/-- `pass2` at `prem2` with the step filled in is `pass` at the corresponding one-argument checker (the same recursion,
the same steps). -/
theorem pass2_eq_pass (prem2 : Machine.State → PinIn → Machine.State → Bool) (stim : Nat → PinIn) :
    ∀ (k j : Nat) (s : Machine.State),
      pass2 prem2 stim k j s
        = pass (fun m p => prem2 m p (Machine.step m p)) stim k j s
  | 0, _, _ => rfl
  | k + 1, j, s => by
    simp only [pass2, pass]
    rw [pass2_eq_pass prem2 stim k (j + 1) (Machine.step s (stim j))]

/-- The pin samples of `pass2` are the pin samples of the trace. -/
theorem pass2_fst (prem2 : Machine.State → PinIn → Machine.State → Bool) (stim : Nat → PinIn) :
    ∀ (k j : Nat) (s : Machine.State),
      (pass2 prem2 stim k j s).1
        = (List.range k).map (fun m => pinsOut (ChipCut.machineStateAt (stimFrom stim j) s m)) := by
  intro k j s
  rw [pass2_eq_pass, pass_fst]

/-- The premise results of `pass2` are `prem2` on the trace, with the same next state the recursion uses. -/
theorem pass2_snd (prem2 : Machine.State → PinIn → Machine.State → Bool) (stim : Nat → PinIn) :
    ∀ (k j : Nat) (s : Machine.State),
      (pass2 prem2 stim k j s).2
        = (List.range k).map (fun m =>
            prem2 (ChipCut.machineStateAt (stimFrom stim j) s m) ((stimFrom stim j) m)
              (Machine.step (ChipCut.machineStateAt (stimFrom stim j) s m) ((stimFrom stim j) m))) := by
  intro k j s
  rw [pass2_eq_pass, pass_snd]

/-- The state recursion of the passes: the state after `k` cycles from `s`, stimulus indexed at `j`. -/
def runTo (stim : Nat → PinIn) : Nat → Nat → Machine.State → Machine.State
  | 0, _, s => s
  | k + 1, j, s => runTo stim k (j + 1) (Machine.step s (stim j))

/-- `runTo` is the machine trace. -/
theorem runTo_eq_machineStateAt (stim : Nat → PinIn) :
    ∀ (k j : Nat) (s : Machine.State),
      runTo stim k j s = ChipCut.machineStateAt (stimFrom stim j) s k
  | 0, _, _ => rfl
  | k + 1, j, s => by
    show runTo stim k (j + 1) (Machine.step s (stim j))
      = ChipCut.machineStateAt (stimFrom stim j) s (k + 1)
    rw [runTo_eq_machineStateAt stim k (j + 1) (Machine.step s (stim j))]
    exact (machineStateAt_shift stim j s k).symm

/-- `pass2` with its end state: pins, premise bits, and the state after the last cycle. -/
def pass2S (prem2 : Machine.State → PinIn → Machine.State → Bool) (stim : Nat → PinIn) :
    Nat → Nat → Machine.State → List Pins × List Bool × Machine.State
  | 0, _, s => ([], [], s)
  | k + 1, j, s =>
      let s' := Machine.step s (stim j)
      let r := pass2S prem2 stim k (j + 1) s'
      (pinsOut s :: r.1, prem2 s (stim j) s' :: r.2.1, r.2.2)

theorem pass2S_fst (prem2 : Machine.State → PinIn → Machine.State → Bool) (stim : Nat → PinIn) :
    ∀ (k j : Nat) (s : Machine.State), (pass2S prem2 stim k j s).1 = (pass2 prem2 stim k j s).1
  | 0, _, _ => rfl
  | k + 1, j, s => by
    show pinsOut s :: (pass2S prem2 stim k (j + 1) (Machine.step s (stim j))).1
      = pinsOut s :: (pass2 prem2 stim k (j + 1) (Machine.step s (stim j))).1
    rw [pass2S_fst prem2 stim k (j + 1) (Machine.step s (stim j))]

theorem pass2S_snd (prem2 : Machine.State → PinIn → Machine.State → Bool) (stim : Nat → PinIn) :
    ∀ (k j : Nat) (s : Machine.State), (pass2S prem2 stim k j s).2.1 = (pass2 prem2 stim k j s).2
  | 0, _, _ => rfl
  | k + 1, j, s => by
    show prem2 s (stim j) (Machine.step s (stim j))
        :: (pass2S prem2 stim k (j + 1) (Machine.step s (stim j))).2.1
      = prem2 s (stim j) (Machine.step s (stim j))
        :: (pass2 prem2 stim k (j + 1) (Machine.step s (stim j))).2
    rw [pass2S_snd prem2 stim k (j + 1) (Machine.step s (stim j))]

/-- **The end state of `pass2S` is the machine trace.** -/
theorem pass2S_state (prem2 : Machine.State → PinIn → Machine.State → Bool) (stim : Nat → PinIn) :
    ∀ (k j : Nat) (s : Machine.State),
      (pass2S prem2 stim k j s).2.2 = ChipCut.machineStateAt (stimFrom stim j) s k
  | 0, _, _ => rfl
  | k + 1, j, s => by
    show (pass2S prem2 stim k (j + 1) (Machine.step s (stim j))).2.2
      = ChipCut.machineStateAt (stimFrom stim j) s (k + 1)
    rw [pass2S_state prem2 stim k (j + 1) (Machine.step s (stim j))]
    exact (machineStateAt_shift stim j s k).symm

/-! ## 3. Trace lemmas -/

/-- `stimFrom` at offset zero is the stimulus itself. -/
theorem stimFrom_zero_eq (stim : Nat → PinIn) : stimFrom stim 0 = stim := rfl

/-- `stimFrom` at cycle `i` is the original stimulus at cycle `j + i`. -/
theorem stimFrom_apply (stim : Nat → PinIn) (j i : Nat) : (stimFrom stim j) i = stim (j + i) := by
  cases j with
  | zero => simp [stimFrom]
  | succ j => rfl

/-- **Agreement.** Two stimuli that agree below `n` give the same machine state at `n`. -/
theorem machineStateAt_congr (stim₁ stim₂ : Nat → PinIn) (init : Machine.State) :
    ∀ n, (∀ i, i < n → stim₁ i = stim₂ i) →
      ChipCut.machineStateAt stim₁ init n = ChipCut.machineStateAt stim₂ init n
  | 0, _ => rfl
  | n + 1, h => by
    rw [ChipCut.machineStateAt_succ, ChipCut.machineStateAt_succ,
      machineStateAt_congr stim₁ stim₂ init n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

/-- **The trace splits at `P`**: the state after `P + m` cycles is the state after `m` cycles from the state at `P`,
under the stimulus from `P` on. -/
theorem machineStateAt_add (stim : Nat → PinIn) (init : Machine.State) (P : Nat) :
    ∀ m, ChipCut.machineStateAt stim init (P + m)
      = ChipCut.machineStateAt (stimFrom stim P) (ChipCut.machineStateAt stim init P) m
  | 0 => rfl
  | m + 1 => by
    rw [show P + (m + 1) = P + m + 1 from rfl, ChipCut.machineStateAt_succ,
      ChipCut.machineStateAt_succ, machineStateAt_add stim init P m]
    exact congrArg (fun p => Machine.step (ChipCut.machineStateAt (stimFrom stim P)
      (ChipCut.machineStateAt stim init P) m) p) (stimFrom_apply stim P m).symm

/-- **The horizon splits**: the first `N` samples are the first `P` then the `N - P` from `P` on. -/
theorem range_map_split {β : Type} (f : Nat → β) (P N : Nat) (hPN : P ≤ N) :
    (List.range N).map f
      = (List.range P).map f ++ (List.range (N - P)).map (fun m => f (P + m)) := by
  have h : List.range N = List.range (P + (N - P)) := by rw [Nat.add_sub_of_le hPN]
  rw [h, List.range_add, List.map_append, List.map_map]
  rfl

/-! ## 4. The factored checker -/

namespace ProtocolSpec

/-- The checker with a shared prefix of `P` cycles: run the prefix once from `init` under `pre` (pins, premise bits,
end state), then continue every parameter from the prefix's end state for `N - P` cycles, at the absolute cycle index
`P`. The prefix and the parameter's stimulus are related by `hpre` in `protocol_sound_factored`. -/
def checkFactored (spec : ProtocolSpec α) (init : Machine.State)
    (prem2 : Machine.State → PinIn → Machine.State → Bool) (pre : Nat → PinIn) (P : Nat) : Bool :=
  let r0 := pass2S prem2 pre P 0 init
  spec.params.all fun a =>
    let r := pass2 prem2 (spec.stim a) (spec.N - P) P r0.2.2
    spec.okL a (r0.1 ++ r.1) && (r0.2.1 ++ r.2).all id

/-- The checker with each parameter's two runs made explicit (definitionally). -/
theorem checkFactored_eq (spec : ProtocolSpec α) (init : Machine.State)
    (prem2 : Machine.State → PinIn → Machine.State → Bool) (pre : Nat → PinIn) (P : Nat) :
    spec.checkFactored init prem2 pre P
      = spec.params.all (fun a =>
          spec.okL a ((pass2S prem2 pre P 0 init).1
              ++ (pass2 prem2 (spec.stim a) (spec.N - P) P (pass2S prem2 pre P 0 init).2.2).1)
            && ((pass2S prem2 pre P 0 init).2.1
              ++ (pass2 prem2 (spec.stim a) (spec.N - P) P (pass2S prem2 pre P 0 init).2.2).2).all id) := rfl

end ProtocolSpec

/-- **Soundness of the factored check.** If the factored check passes and every parameter's stimulus agrees with the
prefix below `P`, then for every parameter the output predicate holds on the machine's pin trace from `init` and the
next-state premise checker holds on every cycle below the horizon — the same conclusion as
`protocol_sound_machine`, with `prem2`'s next state filled in by `Machine.step`. -/
theorem protocol_sound_factored {α : Type} (spec : ProtocolSpec α) (init : Machine.State)
    (prem2 : Machine.State → PinIn → Machine.State → Bool) (pre : Nat → PinIn) (P : Nat)
    (hPN : P ≤ spec.N)
    (hpre : ∀ a, a ∈ spec.params → ∀ n, n < P → spec.stim a n = pre n)
    (hcheck : spec.checkFactored init prem2 pre P = true) :
    ∀ a ∈ spec.params,
      spec.ok a (fun n => pinsAt init (spec.stim a) n) = true ∧
        ∀ n, n < spec.N →
          prem2 (ChipCut.machineStateAt (spec.stim a) init n) ((spec.stim a) n)
            (Machine.step (ChipCut.machineStateAt (spec.stim a) init n) ((spec.stim a) n)) = true := by
  intro a ha
  rw [ProtocolSpec.checkFactored_eq] at hcheck
  obtain ⟨hok, hprem⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcheck a ha)
  have hagree : ∀ i, i < P → (spec.stim a) i = pre i := fun i hi => hpre a ha i hi
  have hstateP : ChipCut.machineStateAt (spec.stim a) init P = ChipCut.machineStateAt pre init P :=
    machineStateAt_congr (spec.stim a) pre init P hagree
  have hprefix : (List.range P).map (fun m => pinsOut (ChipCut.machineStateAt (spec.stim a) init m))
      = (pass2S prem2 pre P 0 init).1 := by
    rw [pass2S_fst, pass2_fst, stimFrom_zero_eq]
    refine List.map_congr_left (fun m hm => ?_)
    rw [machineStateAt_congr (spec.stim a) pre init m
      (fun i hi => hagree i (Nat.lt_trans hi (List.mem_range.mp hm)))]
  have htail : (List.range (spec.N - P)).map
        (fun m => pinsOut (ChipCut.machineStateAt (spec.stim a) init (P + m)))
      = (pass2 prem2 (spec.stim a) (spec.N - P) P (pass2S prem2 pre P 0 init).2.2).1 := by
    rw [pass2_fst]
    refine List.map_congr_left (fun m _ => ?_)
    have hst : (pass2S prem2 pre P 0 init).2.2 = ChipCut.machineStateAt (spec.stim a) init P := by
      rw [pass2S_state, stimFrom_zero_eq]
      exact hstateP.symm
    rw [hst, machineStateAt_add]
  have htrace : (List.range spec.N).map (fun n => pinsOut (ChipCut.machineStateAt (spec.stim a) init n))
      = (pass2S prem2 pre P 0 init).1
        ++ (pass2 prem2 (spec.stim a) (spec.N - P) P (pass2S prem2 pre P 0 init).2.2).1 := by
    rw [range_map_split (fun n => pinsOut (ChipCut.machineStateAt (spec.stim a) init n)) P spec.N hPN,
      hprefix, htail]
  have hprefixPrem : (pass2S prem2 pre P 0 init).2.1
      = (List.range P).map (fun m =>
          prem2 (ChipCut.machineStateAt (spec.stim a) init m) ((spec.stim a) m)
            (Machine.step (ChipCut.machineStateAt (spec.stim a) init m) ((spec.stim a) m))) := by
    rw [pass2S_snd, pass2_snd, stimFrom_zero_eq]
    refine List.map_congr_left (fun m hm => ?_)
    have hm' : m < P := List.mem_range.mp hm
    rw [machineStateAt_congr (spec.stim a) pre init m (fun i hi => hagree i (Nat.lt_trans hi hm')),
      hagree m hm']
  have htailPrem : (pass2 prem2 (spec.stim a) (spec.N - P) P (pass2S prem2 pre P 0 init).2.2).2
      = (List.range (spec.N - P)).map (fun m =>
          prem2 (ChipCut.machineStateAt (spec.stim a) init (P + m)) ((spec.stim a) (P + m))
            (Machine.step (ChipCut.machineStateAt (spec.stim a) init (P + m)) ((spec.stim a) (P + m)))) := by
    rw [pass2_snd]
    refine List.map_congr_left (fun m _ => ?_)
    have hst : (pass2S prem2 pre P 0 init).2.2 = ChipCut.machineStateAt (spec.stim a) init P := by
      rw [pass2S_state, stimFrom_zero_eq]
      exact hstateP.symm
    rw [hst, machineStateAt_add, stimFrom_apply]
  refine ⟨?_, ?_⟩
  · show spec.okL a ((List.range spec.N).map (fun n => pinsOut (ChipCut.machineStateAt (spec.stim a) init n))) = true
    rw [htrace]
    exact hok
  · intro n hn
    rw [List.all_append, Bool.and_eq_true_iff] at hprem
    by_cases hlt : n < P
    · have h1 : ((List.range P).map (fun m =>
          prem2 (ChipCut.machineStateAt (spec.stim a) init m) ((spec.stim a) m)
            (Machine.step (ChipCut.machineStateAt (spec.stim a) init m) ((spec.stim a) m)))).all id = true := by
        rw [← hprefixPrem]
        exact hprem.1
      have hx : (fun m => prem2 (ChipCut.machineStateAt (spec.stim a) init m) ((spec.stim a) m)
          (Machine.step (ChipCut.machineStateAt (spec.stim a) init m) ((spec.stim a) m))) n ∈
          (List.range P).map (fun m => prem2 (ChipCut.machineStateAt (spec.stim a) init m) ((spec.stim a) m)
            (Machine.step (ChipCut.machineStateAt (spec.stim a) init m) ((spec.stim a) m))) :=
        List.mem_map.mpr ⟨n, List.mem_range.mpr hlt, rfl⟩
      exact (List.all_eq_true (p := id)).mp h1 _ hx
    · have h2 : ((List.range (spec.N - P)).map (fun m =>
          prem2 (ChipCut.machineStateAt (spec.stim a) init (P + m)) ((spec.stim a) (P + m))
            (Machine.step (ChipCut.machineStateAt (spec.stim a) init (P + m))
              ((spec.stim a) (P + m))))).all id = true := by
        rw [← htailPrem]
        exact hprem.2
      have hge : P ≤ n := Nat.le_of_not_lt hlt
      have hm : n - P < spec.N - P := by omega
      have hx : (fun m => prem2 (ChipCut.machineStateAt (spec.stim a) init (P + m)) ((spec.stim a) (P + m))
          (Machine.step (ChipCut.machineStateAt (spec.stim a) init (P + m)) ((spec.stim a) (P + m)))) (n - P) ∈
          (List.range (spec.N - P)).map (fun m => prem2 (ChipCut.machineStateAt (spec.stim a) init (P + m))
            ((spec.stim a) (P + m)) (Machine.step (ChipCut.machineStateAt (spec.stim a) init (P + m))
              ((spec.stim a) (P + m)))) :=
        List.mem_map.mpr ⟨n - P, List.mem_range.mpr hm, rfl⟩
      have hb := (List.all_eq_true (p := id)).mp h2 _ hx
      have hb' : prem2 (ChipCut.machineStateAt (spec.stim a) init (P + (n - P)))
          ((spec.stim a) (P + (n - P)))
          (Machine.step (ChipCut.machineStateAt (spec.stim a) init (P + (n - P)))
            ((spec.stim a) (P + (n - P)))) = true := hb
      rw [Nat.add_sub_of_le hge] at hb'
      exact hb'

/-- **Soundness, in the shape of `protocol_sound_machine`**: the premise conclusion is the one-argument checker
`fun m p => prem2 m p (Machine.step m p)`. -/
theorem protocol_sound_factored' {α : Type} (spec : ProtocolSpec α) (init : Machine.State)
    (prem2 : Machine.State → PinIn → Machine.State → Bool) (pre : Nat → PinIn) (P : Nat)
    (hPN : P ≤ spec.N)
    (hpre : ∀ a, a ∈ spec.params → ∀ n, n < P → spec.stim a n = pre n)
    (hcheck : spec.checkFactored init prem2 pre P = true) :
    ∀ a ∈ spec.params,
      spec.ok a (fun n => pinsAt init (spec.stim a) n) = true ∧
        ∀ n, n < spec.N →
          (fun m p => prem2 m p (Machine.step m p))
            (ChipCut.machineStateAt (spec.stim a) init n) ((spec.stim a) n) = true :=
  protocol_sound_factored spec init prem2 pre P hPN hpre hcheck

/-- **No prefix is the plain checker**: `checkFactored` at `P = 0` is `check` with the step filled in. Sanity check
of the factoring (the same computation, only the prefix shared). -/
theorem checkFactored_zero {α : Type} (spec : ProtocolSpec α) (init : Machine.State)
    (prem2 : Machine.State → PinIn → Machine.State → Bool) (pre : Nat → PinIn) :
    spec.checkFactored init prem2 pre 0
      = spec.check init (fun m p => prem2 m p (Machine.step m p)) := by
  rw [ProtocolSpec.checkFactored_eq, ProtocolSpec.check_eq]
  simp only [pass2S, pass2_eq_pass, Nat.sub_zero, List.nil_append]

end Metronome.E2E
