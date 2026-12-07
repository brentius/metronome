import Metronome.E2E.Fast
import Metronome.E2E.Lift

/-!
# Any protocol, on the chip pins

BOTS/PLANS/LEAN_E2E_PLAN.md layers 1 + 2 composed once, for every protocol. A `ProtocolSpec` (finite parameters, a
pin stimulus per parameter, a horizon `N`, a Bool predicate on the first `N` pin samples) whose factored check passes
from the machine start state of some legitimate power-on contents `cont` holds on the pins of the RTL-extracted cut
model, for every parameter.

The per-protocol obligations are exactly the hypotheses: the prefix agreement `hpre` and `P ≤ N` (usually one-line
lemmas about the stimulus), the power-on conditions `initial`, and the single computation `hcheck` (`native_decide`).
`ChipCut.Tables` is the capstone's decode-table hypothesis. Kernel-checked; no `native_decide` here.
-/

namespace Metronome.E2E

open Metronome.Machine

/-- **Any protocol, on the chip pins.** If the factored check of `spec` passes with the real premise checker from the
machine image of the power-on state, then for every parameter the predicate holds on the cut's own pin trace. -/
theorem protocol_chip {α : Type} (spec : ProtocolSpec α) (cont : ChipCut.Contents)
    (tables : ChipCut.Tables) (initial : ChipCut.InitialConditions cont)
    (pre : Nat → PinIn) (P : Nat) (hPN : P ≤ spec.N)
    (hpre : ∀ a, a ∈ spec.params → ∀ n, n < P → spec.stim a n = pre n)
    (hcheck : spec.checkFactored (ChipCut.absChip (ChipCut.resetState cont)) machPinPremisesB2 pre P = true) :
    ∀ a ∈ spec.params,
      spec.okL a ((List.range spec.N).map fun n =>
        ChipCut.pinsOf (ChipCut.cutStateAt (spec.stim a) (ChipCut.resetState cont) n)) = true := by
  intro a ha
  obtain ⟨hok, hprem⟩ :=
    protocol_sound_factored spec (ChipCut.absChip (ChipCut.resetState cont)) machPinPremisesB2 pre P hPN hpre
      hcheck a ha
  have hpins : ∀ n, n ≤ spec.N →
      ChipCut.pinsOf (ChipCut.cutStateAt (spec.stim a) (ChipCut.resetState cont) n) =
        Machine.pinsOut (ChipCut.machineStateAt (spec.stim a) (ChipCut.absChip (ChipCut.resetState cont)) n) :=
    chip_pins_upto (spec.stim a) cont tables initial spec.N
      (fun n hn => machPinPremisesB_sound _ _ (by rw [machPinPremisesB2_eq]; exact hprem n hn))
  have hm : (List.range spec.N).map (fun n => pinsAt (ChipCut.absChip (ChipCut.resetState cont)) (spec.stim a) n)
      = (List.range spec.N).map fun n =>
          ChipCut.pinsOf (ChipCut.cutStateAt (spec.stim a) (ChipCut.resetState cont) n) := by
    refine List.map_congr_left (fun n hn => ?_)
    exact (hpins n (Nat.le_of_lt (List.mem_range.mp hn))).symm
  rw [← hm]
  simpa only [ProtocolSpec.ok, pinsAt] using hok

end Metronome.E2E
