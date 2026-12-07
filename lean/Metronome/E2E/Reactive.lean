import Metronome.E2E.Scenario

/-!
# Closed-loop protocols: the chip coupled with a reactive peer

`Scenario` (`Scenario.lean`) drives the chip with a waveform fixed in advance. Many protocols are not like that: an
I2C target acknowledges what the controller sends, a handshake waits for a ready line, a bus arbitrates. Here the
other side of the wire is a **peer**: any state machine that, every cycle, sees the chip's pin outputs of that cycle
and chooses the chip's pin inputs for that cycle (outputs are registered, so this loop is well defined).

A `Loop` is: parameters, an open-loop prefix shared by every parameter (reset, image load, setup writes — run once),
a peer per parameter that takes over after the prefix, a horizon and a Bool predicate on the pin samples. The
statement is about the **closed-loop system of the RTL-extracted cut and the peer** (`Loop.cutSys`): the peer is fed
the cut's own `pinsOf`, never the machine's.

`Loop.chip` proves, once for every loop: if `Loop.check` passes (the machine spec coupled with the peer, every cycle,
with the real premise checker), the predicate holds on the closed-loop cut trace for every parameter. The open-loop
`Scenario` is the special case of a peer that ignores the chip (`Peer.replay`).

Proof idea: the machine-side closed loop `mSys` defines an input sequence `inputAt`; under that fixed sequence the
capstone's bounded refinement `chip_pins_upto` makes the cut's pins equal the machine's, so the peer fed by the cut
sees the same outputs, chooses the same inputs and the cut's closed loop is the cut driven by `inputAt`.
-/

namespace Metronome.E2E

open Metronome.Machine

/-- A peer device: a state machine that sees the chip's pin outputs of a cycle and drives its inputs for that
cycle. -/
structure Peer (σ : Type) where
  init : σ
  step : σ → Pins → PinIn × σ

namespace Peer

/-- The open-loop peer: play `w`, then `idle`, ignoring the chip. The state is the rest of the tape, so each cycle is
constant time (an index into `w` would make a long replay quadratic). -/
def replay (w : List PinIn) (idle : PinIn := Spi.idlePin) : Peer (List PinIn) where
  init := w
  step l _ := match l with
    | [] => (idle, [])
    | p :: ps => (p, ps)

/-- A stateless peer: the inputs are a function of this cycle's outputs (e.g. a pull-up bus with a fixed responder). -/
def comb (f : Pins → PinIn) : Peer Unit where
  init := ()
  step _ o := (f o, ())

end Peer

/-- A closed-loop protocol: open-loop prefix, then a peer per parameter. -/
structure Loop (α σ : Type) where
  params : List α
  /-- Open-loop prefix shared by every parameter (reset, image load, setup), run once by the checker. -/
  pre : List PinIn
  /-- The peer that drives the pins after the prefix. -/
  peer : α → Peer σ
  /-- The pins during the prefix past its end (unused when `pre` is a list; kept for `getD`). -/
  idle : PinIn := Spi.idlePin
  N : Nat
  okL : α → List Pins → Bool

/-- The closed-loop machine run for `k` cycles from machine state `s` and peer state `q`: pin samples, premise bits,
and the inputs the peer chose. -/
def loopRun {σ : Type} (prem2 : Machine.State → PinIn → Machine.State → Bool) (peer : Peer σ) :
    Nat → σ → Machine.State → List Pins × List Bool × List PinIn
  | 0, _, _ => ([], [], [])
  | k + 1, q, s =>
      let o := pinsOut s
      let r := peer.step q o
      let s' := Machine.step s r.1
      let rest := loopRun prem2 peer k r.2 s'
      (o :: rest.1, prem2 s r.1 s' :: rest.2.1, r.1 :: rest.2.2)

namespace Loop

variable {α σ : Type} (L : Loop α σ)

/-- **The checker**: the prefix once, then every parameter's closed loop from the prefix's end state. -/
def check (init : Machine.State) (prem2 : Machine.State → PinIn → Machine.State → Bool) : Bool :=
  let r0 := passL prem2 L.pre init
  Nat.ble L.pre.length L.N &&
    L.params.all fun a =>
      let r := loopRun prem2 (L.peer a) (L.N - L.pre.length) (L.peer a).init r0.2.2
      L.okL a (r0.1 ++ r.1) && (r0.2.1 ++ r.2.1).all id

/-! ## The closed-loop systems -/

/-- One closed-loop cycle of any system with step `stp` and output map `out`: the prefix's pin during the prefix,
the peer's choice afterwards. -/
def sysStep {S : Type} (stp : S → PinIn → S) (out : S → Pins) (a : α) (n : Nat) (x : S × σ) : S × σ :=
  if n < L.pre.length then (stp x.1 (L.pre.getD n L.idle), x.2)
  else ((stp x.1 ((L.peer a).step x.2 (out x.1)).1), ((L.peer a).step x.2 (out x.1)).2)

/-- The closed-loop system after `n` cycles: chip state and peer state. -/
def sys {S : Type} (stp : S → PinIn → S) (out : S → Pins) (a : α) (s0 : S) : Nat → S × σ
  | 0 => (s0, (L.peer a).init)
  | n + 1 => L.sysStep stp out a n (sys stp out a s0 n)

/-- The input the closed-loop system applies at cycle `n`. -/
def sysInput {S : Type} (stp : S → PinIn → S) (out : S → Pins) (a : α) (s0 : S) (n : Nat) : PinIn :=
  if n < L.pre.length then L.pre.getD n L.idle
  else ((L.peer a).step (L.sys stp out a s0 n).2 (out (L.sys stp out a s0 n).1)).1

/-- **The RTL-extracted cut coupled with the peer**, from power-on contents `cont`. -/
def cutSys (a : α) (cont : ChipCut.Contents := ChipCut.Contents.init) : Nat → ChipCut.State × σ :=
  L.sys ChipCut.step ChipCut.pinsOf a (ChipCut.resetState cont)

/-- The first `N` pin samples of the closed-loop cut. -/
def cutTrace (a : α) (cont : ChipCut.Contents := ChipCut.Contents.init) : List Pins :=
  (List.range L.N).map fun n => ChipCut.pinsOf (L.cutSys a cont n).1

/-- The machine spec coupled with the peer. -/
def mSys (a : α) (cont : ChipCut.Contents := ChipCut.Contents.init) : Nat → Machine.State × σ :=
  L.sys Machine.step pinsOut a (startState cont)

/-- The input sequence of the machine-side closed loop. -/
def inputAt (a : α) (cont : ChipCut.Contents := ChipCut.Contents.init) (n : Nat) : PinIn :=
  L.sysInput Machine.step pinsOut a (startState cont) n

/-! ## Lemmas -/

theorem sys_succ {S : Type} (stp : S → PinIn → S) (out : S → Pins) (a : α) (s0 : S) (n : Nat) :
    L.sys stp out a s0 (n + 1)
      = (stp (L.sys stp out a s0 n).1 (L.sysInput stp out a s0 n),
         if n < L.pre.length then (L.sys stp out a s0 n).2
         else ((L.peer a).step (L.sys stp out a s0 n).2 (out (L.sys stp out a s0 n).1)).2) := by
  simp only [sys, sysStep, sysInput]
  split <;> rfl

/-- The system's state is the open-loop trace under its own input sequence. -/
theorem sys_fst {S : Type} (stp : S → PinIn → S) (out : S → Pins) (a : α) (s0 : S)
    (trace : (Nat → PinIn) → S → Nat → S)
    (h0 : ∀ f s, trace f s 0 = s) (hs : ∀ f s n, trace f s (n + 1) = stp (trace f s n) (f n)) :
    ∀ n, (L.sys stp out a s0 n).1 = trace (L.sysInput stp out a s0) s0 n
  | 0 => (h0 _ _).symm
  | n + 1 => by rw [sys_succ, hs, sys_fst stp out a s0 trace h0 hs n]

theorem mSys_fst (a : α) (cont : ChipCut.Contents) (n : Nat) :
    (L.mSys a cont n).1 = ChipCut.machineStateAt (L.inputAt a cont) (startState cont) n :=
  L.sys_fst Machine.step pinsOut a (startState cont) (fun f s n => ChipCut.machineStateAt f s n)
    (fun _ _ => rfl) (fun _ _ _ => rfl) n

/-- During the prefix the peer state stays at `init`. -/
theorem sys_snd_pre {S : Type} (stp : S → PinIn → S) (out : S → Pins) (a : α) (s0 : S) :
    ∀ n, n ≤ L.pre.length → (L.sys stp out a s0 n).2 = (L.peer a).init
  | 0, _ => rfl
  | n + 1, h => by
    rw [sys_succ, ite_eq_left_of_eq_true _ _ (eq_true (show n < L.pre.length by omega))]
    exact sys_snd_pre stp out a s0 n (by omega)

/-- **The closed-loop run of the checker is the machine-side closed loop**, from any cycle past the prefix. -/
theorem loopRun_eq (prem2 : Machine.State → PinIn → Machine.State → Bool) (a : α) (cont : ChipCut.Contents) :
    ∀ k j, L.pre.length ≤ j →
      loopRun prem2 (L.peer a) k (L.mSys a cont j).2 (L.mSys a cont j).1
        = ((List.range k).map fun m => pinsOut (L.mSys a cont (j + m)).1,
           (List.range k).map fun m => prem2 (L.mSys a cont (j + m)).1 (L.inputAt a cont (j + m))
              (L.mSys a cont (j + m + 1)).1,
           (List.range k).map fun m => L.inputAt a cont (j + m))
  | 0, _, _ => rfl
  | k + 1, j, hj => by
    have hn : ¬ j < L.pre.length := by omega
    have hin : L.inputAt a cont j = ((L.peer a).step (L.mSys a cont j).2 (pinsOut (L.mSys a cont j).1)).1 := by
      show L.sysInput Machine.step pinsOut a (startState cont) j = _
      unfold sysInput
      rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
      rfl
    have hnext : L.mSys a cont (j + 1)
        = (Machine.step (L.mSys a cont j).1 ((L.peer a).step (L.mSys a cont j).2 (pinsOut (L.mSys a cont j).1)).1,
           ((L.peer a).step (L.mSys a cont j).2 (pinsOut (L.mSys a cont j).1)).2) := by
      show L.sys Machine.step pinsOut a (startState cont) (j + 1) = _
      rw [sys_succ, ite_eq_right_of_eq_false _ _ (eq_false hn)]
      show (Machine.step _ (L.inputAt a cont j), _) = _
      rw [hin]
      rfl
    have ih := loopRun_eq prem2 a cont k (j + 1) (by omega)
    rw [hnext] at ih
    simp only [loopRun]
    rw [ih, list_range_succ_map, list_range_succ_map, list_range_succ_map]
    simp only [Nat.add_zero, hin, hnext, Nat.add_assoc, Nat.add_comm 1]

/-! ## The theorem -/

/-- What a passing check gives on the machine side: the predicate on the machine closed loop's pins and the premise
checker on every cycle below the horizon. -/
theorem check_machine (cont : ChipCut.Contents) (prem2 : Machine.State → PinIn → Machine.State → Bool)
    (h : L.check (startState cont) prem2 = true) :
    ∀ a ∈ L.params,
      L.okL a ((List.range L.N).map fun n => pinsOut (L.mSys a cont n).1) = true ∧
      ∀ n, n < L.N → prem2 (L.mSys a cont n).1 (L.inputAt a cont n) (L.mSys a cont (n + 1)).1 = true := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hP, hall⟩ := h
  have hP : L.pre.length ≤ L.N := Nat.le_of_ble_eq_true hP
  intro a ha
  obtain ⟨hok, hprem⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall a ha)
  -- the prefix pass is the machine trace under `inputAt`
  have hagree : ∀ i, i < L.pre.length → L.inputAt a cont (0 + i) = L.pre.getD i L.idle := by
    intro i hi
    show L.sysInput Machine.step pinsOut a (startState cont) (0 + i) = _
    unfold sysInput
    rw [Nat.zero_add, ite_eq_left_of_eq_true _ _ (eq_true hi)]
  have h0 : passL prem2 L.pre (startState cont)
      = pass2S prem2 (L.inputAt a cont) L.pre.length 0 (startState cont) :=
    passL_eq prem2 (L.inputAt a cont) L.idle L.pre 0 _ hagree
  have hend : (passL prem2 L.pre (startState cont)).2.2 = (L.mSys a cont L.pre.length).1 := by
    rw [h0, pass2S_state, stimFrom_zero_eq, mSys_fst]
  have hq : (L.peer a).init = (L.mSys a cont L.pre.length).2 :=
    (L.sys_snd_pre Machine.step pinsOut a (startState cont) L.pre.length (Nat.le_refl _)).symm
  have hloop := L.loopRun_eq prem2 a cont (L.N - L.pre.length) L.pre.length (Nat.le_refl _)
  rw [hend, hq, hloop] at hok hprem
  have hpre1 : (passL prem2 L.pre (startState cont)).1
      = (List.range L.pre.length).map fun n => pinsOut (L.mSys a cont n).1 := by
    rw [h0, pass2S_fst, pass2_fst, stimFrom_zero_eq]
    refine List.map_congr_left (fun m _ => ?_)
    rw [mSys_fst]
  have hpre2 : (passL prem2 L.pre (startState cont)).2.1
      = (List.range L.pre.length).map fun n =>
          prem2 (L.mSys a cont n).1 (L.inputAt a cont n) (L.mSys a cont (n + 1)).1 := by
    rw [h0, pass2S_snd, pass2_snd, stimFrom_zero_eq]
    refine List.map_congr_left (fun m _ => ?_)
    rw [mSys_fst, mSys_fst]
    rfl
  rw [hpre1] at hok
  rw [hpre2] at hprem
  refine ⟨?_, ?_⟩
  · rw [range_map_split _ L.pre.length L.N hP]
    exact hok
  · intro n hn
    rw [← range_map_split (fun n => prem2 (L.mSys a cont n).1 (L.inputAt a cont n) (L.mSys a cont (n + 1)).1)
      L.pre.length L.N hP] at hprem
    exact List.all_eq_true.mp hprem _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)

/-- **Any closed-loop protocol, on the chip pins, from any legitimate power-on contents.** If the checker passes
with the real next-state premise checker, then for every parameter the predicate holds on the pin trace of the
RTL-extracted cut coupled with the peer (the peer sees the cut's own outputs). Kernel-checked; no `native_decide`. -/
theorem chip_of (cont : ChipCut.Contents) (tables : ChipCut.Tables) (initial : ChipCut.InitialConditions cont)
    (h : L.check (startState cont) machPinPremisesB2 = true) :
    ∀ a ∈ L.params, L.okL a (L.cutTrace a cont) = true := by
  intro a ha
  obtain ⟨hok, hprem⟩ := L.check_machine cont machPinPremisesB2 h a ha
  -- the cut, driven open-loop by the machine loop's inputs, shows the machine's pins
  have hpins : ∀ n, n ≤ L.N →
      ChipCut.pinsOf (ChipCut.cutStateAt (L.inputAt a cont) (ChipCut.resetState cont) n) =
        pinsOut (ChipCut.machineStateAt (L.inputAt a cont) (startState cont) n) :=
    chip_pins_upto (L.inputAt a cont) cont tables initial L.N (fun n hn =>
      machPinPremisesB2_sound _ _ _ (by
        have := hprem n hn
        rw [mSys_fst, mSys_fst] at this
        exact this) rfl)
  -- so the closed-loop cut is that open-loop cut, with the machine loop's peer states
  have hsys : ∀ n, n ≤ L.N →
      L.cutSys a cont n = (ChipCut.cutStateAt (L.inputAt a cont) (ChipCut.resetState cont) n, (L.mSys a cont n).2) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have ihn := ih (by omega)
      have hp := hpins n (by omega)
      rw [← mSys_fst] at hp
      show L.sys ChipCut.step ChipCut.pinsOf a (ChipCut.resetState cont) (n + 1) = _
      rw [sys_succ]
      show (ChipCut.step (L.cutSys a cont n).1 (L.sysInput ChipCut.step ChipCut.pinsOf a (ChipCut.resetState cont) n),
          if n < L.pre.length then (L.cutSys a cont n).2
          else ((L.peer a).step (L.cutSys a cont n).2 (ChipCut.pinsOf (L.cutSys a cont n).1)).2) = _
      have hin : L.sysInput ChipCut.step ChipCut.pinsOf a (ChipCut.resetState cont) n = L.inputAt a cont n := by
        show _ = L.sysInput Machine.step pinsOut a (startState cont) n
        unfold sysInput
        split
        · rfl
        · show ((L.peer a).step (L.cutSys a cont n).2 (ChipCut.pinsOf (L.cutSys a cont n).1)).1 = _
          rw [ihn]
          dsimp only
          rw [hp]
          rfl
      rw [hin, ihn]
      show _ = (ChipCut.step (ChipCut.cutStateAt (L.inputAt a cont) (ChipCut.resetState cont) n) (L.inputAt a cont n),
        (L.sys Machine.step pinsOut a (startState cont) (n + 1)).2)
      rw [sys_succ]
      dsimp only
      rw [hp]
      rfl
  have htrace : L.cutTrace a cont = (List.range L.N).map fun n => pinsOut (L.mSys a cont n).1 := by
    refine List.map_congr_left (fun n hn => ?_)
    have hn' := Nat.le_of_lt (List.mem_range.mp hn)
    rw [hsys n hn', mSys_fst]
    exact hpins n hn'
  rw [htrace]
  exact hok

/-- **Any closed-loop protocol, on the chip pins, from power-on.** The instance proof is
`L.chip tables (by native_decide)`. -/
theorem chip (tables : ChipCut.Tables) (h : L.check startState machPinPremisesB2 = true) :
    ∀ a ∈ L.params, L.okL a (L.cutTrace a) = true :=
  L.chip_of ChipCut.Contents.init tables Scenario.init_initial h

/-! ## Splitting the parameter space -/

/-- The same loop with other parameters. -/
def withParams (p : List α) : Loop α σ := { L with params := p }

theorem check_append (init : Machine.State) (prem2 : Machine.State → PinIn → Machine.State → Bool)
    (p q : List α) :
    (L.withParams (p ++ q)).check init prem2
      = ((L.withParams p).check init prem2 && (L.withParams q).check init prem2) := by
  simp only [check, withParams, List.all_append]
  cases Nat.ble L.pre.length L.N <;> simp

end Loop

end Metronome.E2E
