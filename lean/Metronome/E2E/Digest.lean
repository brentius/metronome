import Metronome.E2E.Kit
import Metronome.Debug

/-!
# The execution digest as a fold over the pin registers

`Debug.lean` specifies the digest block (`MCTL`, `MISR`, SPEC_V2 §12.2) register by register and
`Machine/Output.lean` wires it into the executable machine (`Machine.misrNext`). This module turns that into a
*reusable* statement for the E2E scenarios:

* `Digest.step` / `Digest.run` — the CRC-32/MISR recurrence and its fold over a window of words, in the exact
  natural-number form `Machine.misrNext` uses (so `misrNext` unfolds to it definitionally);
* `Digest.words lo hi samples` — the words of a window of **pin samples**;
* `Digest.dataOfPins` — `D = {10'b0, OEN[7:0], OUT[13:0]}` reconstructed from `(uo_out, uio_out, uio_oe)` alone;
* `Digest.dataOfPins_pinsOut` — the reconstruction is the machine's own digest input
  (`s.out.toNat + s.oen.toNat * 2^14`), proved for every machine state;
* `Digest.fold_refines_pins` — a bounded refinement: if `MEN` is set and `FRZ` clear for `k` cycles and no `MCTL`
  clear happens, the machine's `MISR` after those cycles is the fold over the pin words of the window.

The words are the **simulated output-register values**, not the pad levels: `OUT[i]` for an `OEN[i] = 0` pin is a
register value that the pad does not electrically carry (see `code/tests/digest/README.md`). The digest samples the
registers, so the refinement and the scenarios use them, and a board recipe has to reproduce the schedule rather
than decode the pads.
-/

namespace Metronome.E2E

open Metronome.Machine

set_option maxRecDepth 10000

namespace Digest

/-- The CRC-32 generator polynomial in the Galois form `misrNext` uses (`machine.MISR_POLY`). -/
def poly : Nat := 0x04C11DB7

/-- One digest cycle on natural numbers: `M' = ((M << 1) mod 2^32) ^ (M[31] ? poly : 0) ^ D`, the body of
`Machine.misrNext`. -/
def step (m d : Nat) : Nat :=
  (m * 2 % 2 ^ 32) ^^^ (if Util.nbit m 31 then poly else 0) ^^^ d

/-- The seed-to-end fold of `step` over a window of digest words. -/
def run (m : Nat) : List Nat → Nat
  | [] => m
  | d :: ds => run (step m d) ds

/-- `D` of `Machine.misrNext`: `OUT[13:0]` in bits 13..0 and `OEN[7:0]` in bits 21..14. -/
def dataOfState (s : Machine.State) : Nat := s.out.toNat + s.oen.toNat * 2 ^ Tables.N_OUT_PINS

/-- `D = {10'b0, OEN[7:0], OUT[13:0]}` from the three simulated pin buses alone: `OUT[13:8] = uo_out[7:2]`
(O8..O13), `OUT[7:0] = uio_out` (O0..O7) and `OEN = uio_oe`. -/
def dataOfPins (p : Pins) : Nat :=
  (p.2.2 % 256) * 2 ^ 14 + (((p.1 >>> 2) % 64) * 256 + p.2.1 % 256)

/-- The digest words of the available pin samples in `[lo, hi)`. -/
def words (lo hi : Nat) (samples : List Pins) : List Nat :=
  ((samples.drop lo).take (hi - lo)).map dataOfPins

/-- The four little-endian bytes of a 32-bit signature, the order `DBG.MISR` (0x2464) returns them. -/
def bytesLE (m : Nat) : List Nat :=
  [m % 256, m / 256 % 256, m / 65536 % 256, m / 16777216 % 256]

/-! ## Fold algebra -/

@[simp] theorem run_nil (m : Nat) : run m [] = m := rfl

theorem run_cons (m d ds) : run m (d :: ds) = run (step m d) ds := rfl

/-- The fold is a `List.foldl`. -/
theorem run_eq_foldl (m : Nat) (ds : List Nat) : run m ds = ds.foldl step m := by
  induction ds generalizing m with
  | nil => rfl
  | cons d ds ih => simp only [run_cons, List.foldl_cons, ih]

/-- Splitting a window: the fold over `xs ++ ys` starts where the fold over `xs` ended. -/
theorem run_append (m : Nat) (xs ys : List Nat) : run m (xs ++ ys) = run (run m xs) ys := by
  induction xs generalizing m with
  | nil => rfl
  | cons d ds ih => simp only [run_cons, List.cons_append, ih]

/-- A cleared digest stays zero until a word is folded in. -/
theorem run_zero_nil : run 0 [] = 0 := rfl

/-- Folding one zero word is the polynomial shift alone. -/
theorem step_zero (m : Nat) : step m 0 = m * 2 % 2 ^ 32 ^^^ (if Util.nbit m 31 then poly else 0) := by
  unfold step
  simp

/-! ## The pin reconstruction is the machine's digest input -/

/-- The `(uo_out, uio_out, uio_oe)` reconstruction of `D` is exactly the machine's `{OEN, OUT}` word: the pad wires
carry the output registers (`pinsOut`), and the extra `uo_out` bits (MISO and IRQ) sit below bit 2. -/
theorem dataOfPins_pinsOut (s : Machine.State) : dataOfPins (Machine.pinsOut s) = dataOfState s := by
  unfold dataOfPins dataOfState Machine.pinsOut Util.b2n
  simp only [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 from rfl, show (2 : Nat) ^ 2 = 4 from rfl,
    show (2 : Nat) ^ 14 = 16384 from rfl, show (2 : Nat) ^ Tables.N_OUT_PINS = 16384 from rfl]
  have ho : s.out.toNat < 16384 := by simpa using s.out.isLt
  have he : s.oen.toNat < 256 := by simpa using s.oen.isLt
  have hb : (if s.ctrl.irq then 1 else 0) * 2 + (if Machine.Util.bit s.host.tx 7 then 1 else 0) < 4 := by
    split <;> split <;> omega
  have hdiv : (s.out.toNat / 256 * 4 + (if s.ctrl.irq then 1 else 0) * 2 +
      (if Machine.Util.bit s.host.tx 7 then 1 else 0)) / 4 = s.out.toNat / 256 := by omega
  have hmod : s.out.toNat / 256 % 64 = s.out.toNat / 256 := Nat.mod_eq_of_lt (by omega)
  have hsplit : s.out.toNat / 256 * 256 + s.out.toNat % 256 = s.out.toNat := by
    have := Nat.div_add_mod s.out.toNat 256
    omega
  have hom : s.out.toNat % 256 % 256 = s.out.toNat % 256 := Nat.mod_eq_of_lt (by omega)
  rw [Nat.mod_eq_of_lt he, hdiv, hmod, hom, hsplit]
  omega

/-! ## Bounded refinement against `Machine.misrNext` -/

/-- **The single-cycle refinement.** With the digest enabled and not frozen, and no `MCTL` clear, the block's own
next-state equation (`Machine.misrNext`, §12.2) is the arithmetic `step` at the state's `D`. -/
theorem misrNext_advances (s : Machine.State) (hmen : s.dbg.men = true) (hfr : s.dbg.frz = false) :
    Machine.misrNext s false = BitVec.ofNat 32 (step s.dbg.misr.toNat (dataOfState s)) := by
  unfold Machine.misrNext step dataOfState Util.nbit Util.bv
  simp only [hmen, hfr, Bool.true_and, Bool.not_false, ite_true]
  congr 1

/-- **Bounded digest refinement.** Over `k` cycles in which the digest is enabled, not frozen and not cleared, the
machine's `MISR` is the fold of `step` over the words of the same window. `states j` is the machine state of cycle
`j`, and `hstep` is the block's own next-state relation at each cycle (`misrNext` with no clear), so this iterates
the chip relation rather than restating the fold. -/
theorem fold_refines (states : Nat → Machine.State) (k : Nat)
    (hstep : ∀ j, j < k → (states (j + 1)).dbg.misr.toNat =
      step (states j).dbg.misr.toNat (dataOfState (states j))) :
    (states k).dbg.misr.toNat =
      run (states 0).dbg.misr.toNat ((List.range k).map fun j => dataOfState (states j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep' : ∀ j, j < k → (states (j + 1)).dbg.misr.toNat =
        step (states j).dbg.misr.toNat (dataOfState (states j)) :=
      fun j hj => hstep j (Nat.lt_trans hj (Nat.lt_succ_self k))
    rw [show (states (k + 1)).dbg.misr.toNat =
        step (states k).dbg.misr.toNat (dataOfState (states k)) from hstep k (Nat.lt_succ_self k)]
    rw [ih hstep']
    rw [List.range_succ, List.map_append, run_append]
    rfl

/-- The same refinement with the words taken from the **pin trace** instead of the machine state. -/
theorem fold_refines_pins (states : Nat → Machine.State) (k : Nat)
    (hstep : ∀ j, j < k → (states (j + 1)).dbg.misr.toNat =
      step (states j).dbg.misr.toNat (dataOfState (states j))) :
    (states k).dbg.misr.toNat =
      run (states 0).dbg.misr.toNat
        ((List.range k).map fun j => dataOfPins (Machine.pinsOut (states j))) := by
  rw [fold_refines states k hstep]
  congr 1
  exact List.map_congr_left (fun j _ => (dataOfPins_pinsOut (states j)).symm)

end Digest

open Metronome.ChipCut

/-- Bounded chip refinement also transfers the digest register at every
cycle through the horizon. -/
theorem chip_misr_upto (pins : Nat → Machine.PinIn) (cont : Contents)
    (tables : Tables) (initial : InitialConditions cont) (N : Nat)
    (env : ∀ n < N, MachPinPremises
      (machineStateAt pins (absChip (resetState cont)) n) (pins n)) :
    ∀ n, n ≤ N → (cutStateAt pins (resetState cont) n).dbgDigest.misr =
      (machineStateAt pins (absChip (resetState cont)) n).dbg.misr := by
  intro n hn
  exact (trace_refines_upto pins cont tables initial N env n hn).dbg.2.2.2.2.1.symm

end Metronome.E2E
