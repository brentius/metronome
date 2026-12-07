import Metronome.E2E.Chip
import Metronome.E2E.Load

/-!
# The protocol framework: a `Scenario` is all a new protocol has to write

`ProtocolSpec` (`Protocol.lean`) plus `protocol_chip` (`Chip.lean`) already prove "any protocol" once, but every
instance still had to supply a shared prefix function, its length, two agreement lemmas and a performance-aware
stimulus (the UART instance needed `opaque` constants and a transparency file for that). A `Scenario` removes all of
it. An instance writes **data only**:

* `params` — the finite parameter space (bytes, clock speeds, phases, ...);
* `pre` — the waveform shared by every parameter, as a list of pin inputs (reset, SPI image load, setup writes);
* `body a` — the waveform of parameter `a` that follows it (a host write, a peer's clock and data, ...);
* `idle` — what the pins hold after the body (default: the SPI host link idle, `CS_N` high);
* `N` — the horizon in cycles; `okL a` — a Bool predicate on the first `N` pin samples (see `Expect.lean`).

The stimulus is `(pre ++ body a).getD n idle`: an ordinary definition, so the final statement is transparent.
`Scenario.check` runs the prefix once and then every parameter's tail, walking the waveform *lists* (no indexing, so
no quadratic cost and no `opaque` constants), with the real next-state premise checker on every cycle.

`Scenario.chip` (kernel-checked, no `native_decide`) turns one passing `check` into the end-to-end theorem on the
pins of the RTL-extracted cut, for every parameter. An instance's proof is then one line:

    theorem my_protocol_chip (tables : ChipCut.Tables) : ∀ a ∈ sc.params, sc.okL a (sc.chipTrace a) = true :=
      sc.chip tables (by native_decide)
-/

namespace Metronome.E2E

open Metronome.Machine

/-! ## 1. A list-driven pass -/

/-- Run the machine over the waveform `w` from `s`: pin samples, next-state premise bits, end state. -/
def passL (prem2 : Machine.State → PinIn → Machine.State → Bool) :
    List PinIn → Machine.State → List Pins × List Bool × Machine.State
  | [], s => ([], [], s)
  | p :: ps, s =>
      let s' := Machine.step s p
      let r := passL prem2 ps s'
      (pinsOut s :: r.1, prem2 s p s' :: r.2.1, r.2.2)

/-- **`passL` is `pass2S`** on any indexed stimulus that agrees with the list from cycle `j` on. -/
theorem passL_eq (prem2 : Machine.State → PinIn → Machine.State → Bool) (f : Nat → PinIn) (d : PinIn) :
    ∀ (w : List PinIn) (j : Nat) (s : Machine.State),
      (∀ i, i < w.length → f (j + i) = w.getD i d) →
        passL prem2 w s = pass2S prem2 f w.length j s
  | [], _, _, _ => rfl
  | p :: ps, j, s, h => by
    have h0 : f j = p := by simpa using h 0 (by simp)
    have hs : ∀ i, i < ps.length → f (j + 1 + i) = ps.getD i d := fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    show (let s' := Machine.step s p
          let r := passL prem2 ps s'
          (pinsOut s :: r.1, prem2 s p s' :: r.2.1, r.2.2))
        = (let s' := Machine.step s (f j)
           let r := pass2S prem2 f ps.length (j + 1) s'
           (pinsOut s :: r.1, prem2 s (f j) s' :: r.2.1, r.2.2))
    rw [h0]
    dsimp only
    rw [passL_eq prem2 f d ps (j + 1) _ hs]

/-! ## 2. Scenarios -/

/-- A protocol scenario: data only (see the module docstring). -/
structure Scenario (α : Type) where
  /-- The finite parameter space. -/
  params : List α
  /-- The waveform shared by every parameter (reset pulse, image load, setup). -/
  pre : List PinIn
  /-- The waveform of one parameter, after `pre`. -/
  body : α → List PinIn
  /-- The pins after the body, to the horizon. -/
  idle : PinIn := Spi.idlePin
  /-- The horizon in cycles. -/
  N : Nat
  /-- The Bool predicate on the first `N` pin samples (index = cycle). -/
  okL : α → List Pins → Bool

/-- The power-on start state of the machine (the abstraction of the cut's reset state). -/
def startState (cont : ChipCut.Contents := ChipCut.Contents.init) : Machine.State :=
  ChipCut.absChip (ChipCut.resetState cont)

namespace Scenario

variable {α : Type} (sc : Scenario α)

/-- The pin stimulus of parameter `a`: the shared prefix, the body, then `idle`. -/
def stim (a : α) (n : Nat) : PinIn := (sc.pre ++ sc.body a).getD n sc.idle

/-- The waveform a parameter's tail runs over: the body padded with `idle` and cut to the rest of the horizon. -/
def tail (a : α) : List PinIn := ((sc.body a) ++ List.replicate sc.N sc.idle).take (sc.N - sc.pre.length)

/-- **The checker.** The prefix once from `init`, then every parameter's tail from the prefix's end state; the
predicate on the `N` samples and the premise checker on every cycle. Also checks that the prefix fits the horizon. -/
def check (init : Machine.State) (prem2 : Machine.State → PinIn → Machine.State → Bool) : Bool :=
  let r0 := passL prem2 sc.pre init
  Nat.ble sc.pre.length sc.N &&
    sc.params.all fun a =>
      let r := passL prem2 (sc.tail a) r0.2.2
      sc.okL a (r0.1 ++ r.1) && (r0.2.1 ++ r.2.1).all id

/-- The scenario as a `ProtocolSpec`. -/
def toSpec : ProtocolSpec α where
  params := sc.params
  stim := sc.stim
  N := sc.N
  okL := sc.okL

/-- The shared prefix as an indexed stimulus. -/
def preStim (n : Nat) : PinIn := sc.pre.getD n sc.idle

/-- The first `N` pin samples of the **RTL-extracted cut** under parameter `a`, from power-on contents `cont`. -/
def chipTrace (a : α) (cont : ChipCut.Contents := ChipCut.Contents.init) : List Pins :=
  (List.range sc.N).map fun n => ChipCut.pinsOf (ChipCut.cutStateAt (sc.stim a) (ChipCut.resetState cont) n)

/-! ### List lemmas -/

theorem getD_append_replicate (l : List PinIn) (m i : Nat) (d : PinIn) :
    (l ++ List.replicate m d).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
      List.getElem?_eq_none (show l.length ≤ i by omega)]
    split <;> rfl

theorem tail_length (a : α) (hP : sc.pre.length ≤ sc.N) : (sc.tail a).length = sc.N - sc.pre.length := by
  simp only [tail, List.length_take, List.length_append, List.length_replicate]
  omega

theorem stim_pre (a : α) (n : Nat) (hn : n < sc.pre.length) : sc.stim a n = sc.preStim n := by
  simp only [stim, preStim, List.getD_eq_getElem?_getD, List.getElem?_append_left hn]

theorem stim_tail (a : α) (i : Nat) (hi : i < sc.N - sc.pre.length) :
    sc.stim a (sc.pre.length + i) = (sc.tail a).getD i sc.idle := by
  have h1 : sc.stim a (sc.pre.length + i) = (sc.body a).getD i sc.idle := by
    simp only [stim, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have h2 : (sc.tail a).getD i sc.idle = ((sc.body a) ++ List.replicate sc.N sc.idle).getD i sc.idle := by
    simp only [tail, List.getD_eq_getElem?_getD, List.getElem?_take, hi, ite_true]
  rw [h1, h2, getD_append_replicate]

/-- **The list checker is the factored checker** of `toSpec`, with prefix `preStim` of length `pre.length`. -/
theorem check_factored (init : Machine.State) (prem2 : Machine.State → PinIn → Machine.State → Bool)
    (h : sc.check init prem2 = true) :
    sc.pre.length ≤ sc.N ∧ sc.toSpec.checkFactored init prem2 sc.preStim sc.pre.length = true := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hP, hall⟩ := h
  have hP : sc.pre.length ≤ sc.N := Nat.le_of_ble_eq_true hP
  refine ⟨hP, ?_⟩
  have h0 : passL prem2 sc.pre init = pass2S prem2 sc.preStim sc.pre.length 0 init :=
    passL_eq prem2 sc.preStim sc.idle sc.pre 0 init (fun i _ => by simp [preStim])
  rw [ProtocolSpec.checkFactored_eq, ← h0]
  rw [List.all_eq_true] at hall ⊢
  intro a ha
  have hT : passL prem2 (sc.tail a) (passL prem2 sc.pre init).2.2
      = pass2S prem2 (sc.stim a) (sc.N - sc.pre.length) sc.pre.length (passL prem2 sc.pre init).2.2 := by
    have := passL_eq prem2 (sc.stim a) sc.idle (sc.tail a) sc.pre.length (passL prem2 sc.pre init).2.2
      (fun i hi => sc.stim_tail a i (by rw [sc.tail_length a hP] at hi; exact hi))
    rw [this, sc.tail_length a hP]
  have := hall a ha
  rw [hT] at this
  show (sc.okL a ((passL prem2 sc.pre init).1
          ++ (pass2 prem2 (sc.stim a) (sc.N - sc.pre.length) sc.pre.length (passL prem2 sc.pre init).2.2).1)
        && ((passL prem2 sc.pre init).2.1
          ++ (pass2 prem2 (sc.stim a) (sc.N - sc.pre.length) sc.pre.length (passL prem2 sc.pre init).2.2).2).all id)
      = true
  rw [← pass2S_fst, ← pass2S_snd]
  exact this

/-! ## 3. The end-to-end theorem, once for every scenario -/

/-- **Any scenario, on the chip pins, from any legitimate power-on contents.** If the list checker passes with the
real next-state premise checker from the machine image of the power-on state, the predicate holds on the cut's own pin
trace for every parameter. Kernel-checked; no `native_decide`. -/
theorem chip_of (cont : ChipCut.Contents) (tables : ChipCut.Tables) (initial : ChipCut.InitialConditions cont)
    (h : sc.check (startState cont) machPinPremisesB2 = true) :
    ∀ a ∈ sc.params, sc.okL a (sc.chipTrace a cont) = true := by
  obtain ⟨hP, hf⟩ := sc.check_factored _ _ h
  exact protocol_chip sc.toSpec cont tables initial sc.preStim sc.pre.length hP
    (fun a _ n hn => sc.stim_pre a n hn) hf

/-- The power-on contents (zero latches and memories) are legitimate. -/
theorem init_initial : ChipCut.InitialConditions ChipCut.Contents.init where
  ramOwner := rfl
  maskedZero := ChipCut.Discharge.BankWire.maskedZero_zero
  cfgSize := by
    simp [ChipCut.Contents.init, Machine.Config.zero, Machine.Util.bzero, ByteArray.size]

/-- **Any scenario, on the chip pins, from the power-on state.** The instance proof is
`sc.chip tables (by native_decide)`. -/
theorem chip (tables : ChipCut.Tables) (h : sc.check startState machPinPremisesB2 = true) :
    ∀ a ∈ sc.params, sc.okL a (sc.chipTrace a) = true :=
  sc.chip_of ChipCut.Contents.init tables init_initial h

/-! ## 4. Splitting the parameter space (for parallel `native_decide` modules) -/

/-- The same scenario with other parameters. -/
def withParams (p : List α) : Scenario α := { sc with params := p }

/-- The check of a concatenation is the conjunction of the checks. -/
theorem check_append (init : Machine.State) (prem2 : Machine.State → PinIn → Machine.State → Bool)
    (p q : List α) :
    (sc.withParams (p ++ q)).check init prem2
      = ((sc.withParams p).check init prem2 && (sc.withParams q).check init prem2) := by
  have ht : ∀ r : List α, (sc.withParams r).tail = sc.tail := fun _ => rfl
  simp only [check, ht]
  simp only [withParams, List.all_append]
  cases Nat.ble sc.pre.length sc.N <;> simp

end Scenario

end Metronome.E2E
