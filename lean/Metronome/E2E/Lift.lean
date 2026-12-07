/-
# Machine-side pin premises and bounded whole-chip refinement

`Metronome.ChipCut.trace_refines'_all` states the whole-chip refinement from
per-cycle premises on *cut* (RTL-model) states (`PinPremises`).  This file
restates those premises on the Lean machine state alone, so that a later
per-program theorem can discharge them by running the machine
(`Machine.step`), and gives a bounded-horizon form of the refinement.

## The two premises, moved to the machine

* `host_sck_spacing` (`ChipCut/Discharge/HostPinWire.lean`): a byte-completing
  SPI edge never coincides with a host register-read acknowledgement or a host
  data-RAM landing.  On the machine the same edge is `machCompleting` (the `SR`
  test on the machine's own synchroniser words `m.sync.ui2/uio2/uip/uiop`, i.e.
  `SCK = ui2[0]`, `CS_N = ui2[1]`, and `m.host.nbit = 7`), and the conclusion
  is `m.host.ldV = false` (the cut's `rack`, `Bridge.Host.LinkRel.rack`) and
  `(m.ramOwner == 4) = false` (the cut's `hostLand`, `ChipRel.ramOwner`).
* `stream_mode_quiet` (`ChipCut/Discharge/CoreCombWire.lean`): a stream's
  effective mode may change only while the stream is completely idle.  On the
  machine the mode is `Discharge.machMode` (`Machine.streamMode` of
  `cfgView m.cfg` and `m.dbg`), and "idle" is `LD = RQ = NV = PV = 0` before the
  step and `PV = 0` after it.

## What the implication consumes

`pinPremises_of_mach` needs `ChipRel` at the cycle *and* at its successor: the
cut's `stateMode` of the next cycle is read from the next registered
configuration/debug state, so the mode comparison is made through
`ChipRel (step s pin) (Machine.step m pin)`.  That relation is exactly what
`ChipCut.chip_step_refines'` produces on the trace, and `chip_pins_upto`
threads `ChipRel` at index `n + 1` through its induction; it is not an extra
user obligation.  Everything else (`LD`/`RQ`/`PV`, `rack`, `hostLand`) comes
from `ChipRel` at the cycle.

`NV` is *not* related by `ChipRel` on stream 1 (the non-capture stream: `BufRel`
only relates `NV` when `CAP = 1`).  That is harmless: the cut-side fact is the
trace invariant `streamOne_nv_false`, proved here by induction on the cut trace
(the cut's `nvNext` only sets `NV` in the replay branch, which needs `CAP = 1`).
The machine-side demand `m.streams[1].nv = false` is carried in
`MachPinPremises` rather than derived: the machine's `streamNext` likewise sets
`NV` only in its mode-3 replay branch (and clears it on a rewind), so it holds
on every reset-started machine trace, but that is not needed for the refinement
and is left to the program check (`machPinPremisesB` evaluates it).

`chip_pins_upto` is the contract of `BOTS/PLANS/LEAN_E2E_PLAN.md` § "Interface
contract": bounded premises on the machine trace imply that the cut drives the
machine's pins at every index up to the bound.  No document may be edited from
this file; the contract is quoted there.

No `sorry`, no `admit`, no `native_decide`, no new axioms.
-/

import Metronome.ChipCut.Assembly

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

namespace Metronome.E2E

open Metronome
open Metronome.ChipCut
open Metronome.ChipCut.Discharge

/-! ## 1. The machine-side SPI completing edge

The cut's `HostCmd.sr` reads the 16-bit synchroniser words
`SpiPins.sync.s2`/`sp`; `ChipRel.sync` says those are the machine's
`ui2 ++ uio2` and `uip ++ uiop`.  Testing the machine's own words with the same
bit extractor therefore reproduces the cut's `SR`, with no bit-level arithmetic
in the statement. -/

/-- The machine's synchronised pin word `{ui_in, uio_in}` (`SCK = bit 8`,
`CS_N = bit 9`, `MOSI = bit 10`): `Machine.SyncSt`'s second stage. -/
def machSpiWord (m : Machine.State) : BitVec 16 := m.sync.ui2 ++ m.sync.uio2

/-- The machine's previous synchronised pin word (`sp`, the cut's `sckPrev`). -/
def machSpiPrev (m : Machine.State) : BitVec 16 := m.sync.uip ++ m.sync.uiop

/-- The machine's SPI byte-completing edge: `CS_N` low, `SCK` rising, and the
bit count at 7 — the machine form of `HostCmd.completing` on the cut's link.
The replay overlay of `Machine.pinView` touches only `lvl`/`prev`, not these
three host-link bits, so this is `pinView`'s `sckRise && !csn` spelled out. -/
def machCompleting (m : Machine.State) : Bool :=
  !SpiPins.bit (machSpiWord m) 9 && SpiPins.bit (machSpiWord m) 8 &&
    !SpiPins.bit (machSpiPrev m) 8 && (m.host.nbit == 7)

/-- **`completing` bridge.**  Under `ChipRel` the cut's completing edge is the
machine's: the synchroniser words are equal (`SyncRel`), and the cut's bit count
is the machine's `nbit` (`LinkRel.bitc`). -/
theorem completing_eq (s : State) (m : Machine.State) (pin : Machine.PinIn)
    (hrel : ChipRel s m) :
    HostCmd.completing (s.hostRead.toHostCmd s.hostCmd.cmd) (hostReadIn s pin).toHostCmd
      = machCompleting m := by
  obtain ⟨-, hs2, hsp⟩ := hrel.sync
  have hbitc : (s.hostRead.toHostCmd s.hostCmd.cmd).bitc = m.host.nbit := hrel.host.base.bitc
  simp only [HostCmd.completing, HostCmd.sr, HostRead.Input.toHostCmd, hostReadIn,
    machCompleting, machSpiWord, machSpiPrev, SpiPins.sck, SpiPins.sckPrev, SpiPins.csN,
    hs2, hsp, hbitc]

/-! ## 2. The machine-side premises -/

/-- **The pin premises stated on the machine state and the cycle's pins only.**

`hostSpacing` is `host_sck_spacing` with `rack` read as `m.host.ldV` and
`hostLand` as `m.ramOwner == 4`.  `streamQuiet` is `stream_mode_quiet` with the
mode read as `machMode` and the stream registers as the machine's own; note that
`machMode` at the *next* state is a function of `Machine.step m pin`, so the
premise is checkable by running the machine. -/
structure MachPinPremises (m : Machine.State) (pin : Machine.PinIn) : Prop where
  /-- A completing SPI edge has no waiting register-read acknowledgement and no
  host data-RAM landing. -/
  hostSpacing : machCompleting m = true → m.host.ldV = false ∧ (m.ramOwner == 4) = false
  /-- A mode change needs the stream completely idle before the step and no
  pending byte after it. -/
  streamQuiet : ∀ k : Fin 2, machMode (Machine.step m pin) k ≠ machMode m k →
    m.streams[k].ld = false ∧ m.streams[k].rq = false ∧ m.streams[k].nv = false ∧
      m.streams[k].pv = false ∧ (Machine.step m pin).streams[k].pv = false

/-- The per-stream quietness as a boolean: either the stream is idle (so the
implication is vacuous), or its mode does not change.  The idle disjunct comes
first so that a concrete idle state evaluates without decoding the
configuration image. -/
def machQuietB (m : Machine.State) (pin : Machine.PinIn) (k : Fin 2) : Bool :=
  ((m.streams[k].ld == false && m.streams[k].rq == false && m.streams[k].nv == false &&
      m.streams[k].pv == false && (Machine.step m pin).streams[k].pv == false) ||
    (machMode (Machine.step m pin) k == machMode m k))

/-- The computable form of `MachPinPremises`. -/
def machPinPremisesB (m : Machine.State) (pin : Machine.PinIn) : Bool :=
  ((machCompleting m == false) || (m.host.ldV == false && (m.ramOwner == 4) == false)) &&
    (machQuietB m pin 0 && machQuietB m pin 1)

/-- One stream's boolean quietness implies its clause. -/
theorem machQuietB_sound (m : Machine.State) (pin : Machine.PinIn) (k : Fin 2)
    (h : machQuietB m pin k = true) :
    machMode (Machine.step m pin) k ≠ machMode m k →
      m.streams[k].ld = false ∧ m.streams[k].rq = false ∧ m.streams[k].nv = false ∧
        m.streams[k].pv = false ∧ (Machine.step m pin).streams[k].pv = false := by
  intro hne
  rw [machQuietB] at h
  rcases Bool.or_eq_true_iff.mp h with hidle | heq
  · simp only [Bool.and_eq_true] at hidle
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hidle
    exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4,
      beq_iff_eq.mp h5⟩
  · exact absurd (beq_iff_eq.mp heq) hne

/-- **`machPinPremisesB` is sound.** -/
theorem machPinPremisesB_sound (m : Machine.State) (pin : Machine.PinIn) :
    machPinPremisesB m pin = true → MachPinPremises m pin := by
  intro h
  obtain ⟨hhost, hquiet⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hq0, hq1⟩ := Bool.and_eq_true_iff.mp hquiet
  refine ⟨?_, ?_⟩
  · intro hc
    have hh : (m.host.ldV == false) && ((m.ramOwner == 4) == false) = true := by
      simpa [hc] using hhost
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hh
    exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
  · intro k
    have hk : k.val = 0 ∨ k.val = 1 := by have := k.isLt; omega
    rcases hk with hk | hk
    · have hk' : k = 0 := Fin.ext (by simpa using hk)
      rw [hk']
      exact machQuietB_sound m pin 0 hq0
    · have hk' : k = 1 := Fin.ext (by simpa using hk)
      rw [hk']
      exact machQuietB_sound m pin 1 hq1

/-! ## 3. From the machine premises to the cut premises -/

/-- The cut's mode of the *next* state is the machine's mode after the step,
given `ChipRel` at the next state pair (the cut's `stateMode` reads the next
registered configuration/debug state). -/
theorem stateMode_step_eq (s : State) (m : Machine.State) (pin : Machine.PinIn)
    (hrel' : ChipRel (step s pin) (Machine.step m pin)) (k : Fin 2) :
    stateMode (step s pin) k = machMode (Machine.step m pin) k :=
  (stateMode_eq (step s pin) k).trans
    (machMode_congr (step s pin) (Machine.step m pin) hrel' k).symm

/-- **`host_sck_spacing` on the machine side.** -/
theorem host_sck_spacing_of_mach (s : State) (m : Machine.State) (pin : Machine.PinIn)
    (hrel : ChipRel s m) (h : MachPinPremises m pin) :
    host_sck_spacing s pin := by
  intro hc
  have hcc : machCompleting m = true := by
    rw [← completing_eq s m pin hrel]
    exact hc
  obtain ⟨hld, hrm⟩ := h.hostSpacing hcc
  have hrack : s.hostRead.rack = m.host.ldV := hrel.host.base.rack
  have hland : hostLand s = (m.ramOwner == 4) := by
    show (s.cont.ramOwner == 4) = (m.ramOwner == 4)
    rw [hrel.ramOwner]
  exact ⟨by rw [hrack]; exact hld, by rw [hland]; exact hrm⟩

/-- **`PinPremises` from `MachPinPremises`.**  `hrel` is `ChipRel` at the cycle
(host registers, stream flags), `hrel'` is `ChipRel` at its successor (the next
cycle's mode); `hnv` is the cut-side trace invariant for the non-capture
stream's `NV`, which `ChipRel` does not carry. -/
theorem pinPremises_of_mach (s : State) (m : Machine.State) (pin : Machine.PinIn)
    (hrel : ChipRel s m) (hrel' : ChipRel (step s pin) (Machine.step m pin))
    (hnv : (streamAt s 1).nv = false) (h : MachPinPremises m pin) :
    PinPremises s pin := by
  refine ⟨host_sck_spacing_of_mach s m pin hrel h, ?_⟩
  intro k hq
  have hnext : stateMode (step s pin) k = machMode (Machine.step m pin) k :=
    stateMode_step_eq s m pin hrel' k
  have hcur : stateMode s k = machMode m k :=
    (stateMode_eq s k).trans (machMode_congr s m hrel k).symm
  have hq' : machMode (Machine.step m pin) k ≠ machMode m k := by
    intro he
    exact hq (by rw [hnext, hcur]; exact he)
  obtain ⟨hldM, hrqM, hnvM, hpvM, hpvM'⟩ := h.streamQuiet k hq'
  obtain ⟨-, -, -, -, -, hrq, hld, -, hpv, -, hbuf⟩ := hrel.streams k
  obtain ⟨-, -, -, -, -, -, -, -, hpv', -, -⟩ := hrel'.streams k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hld]; exact hldM
  · rw [hrq]; exact hrqM
  · by_cases hk0 : k.val = 0
    · have hcap : (k.val == 0) = true := by simp [hk0]
      rw [hbuf.nv_eq hcap]
      exact hnvM
    · have hk1 : k.val = 1 := by have := k.isLt; omega
      rw [hk1]
      exact hnv
  · rw [hpv]; exact hpvM
  · rw [hpv']; exact hpvM'

/-! ## 4. Trace invariants on the cut side -/

/-- `Stream.nvNext` never sets `NV` on a non-capture stream. -/
theorem nvNext_cap_false (s : Stream.State) (i : Stream.Input) :
    Stream.nvNext false s i = s.nv := by
  simp [Stream.nvNext, Stream.rpl]

/-- Stream 1 (the non-capture stream) never has `NV` set: the cut's
`nvNext` only sets it in the replay branch, which needs `CAP = 1`. -/
theorem streamOne_nv_false (pins : Nat → Machine.PinIn) (cont : Contents) :
    ∀ n, (streamAt (cutStateAt pins (resetState cont) n) 1).nv = false := by
  intro n
  induction n with
  | zero =>
    rw [cutStateAt, streamAt_resetState]
    rfl
  | succ n ih =>
    rw [cutStateAt_succ]
    by_cases hact : runRst (cutStateAt pins (resetState cont) n) (pins n) = true
    · rw [show step (cutStateAt pins (resetState cont) n) (pins n)
          = activeStep (cutStateAt pins (resetState cont) n) (pins n) from by simp [step, hact]]
      rw [streamAt_activeStep _ _ ⟨1, by omega⟩]
      show Stream.nvNext (((⟨1, by omega⟩ : Fin 2).val == 0))
        (streamAt (cutStateAt pins (resetState cont) n) 1)
        (streamIn (cutStateAt pins (resetState cont) n) (pins n) 1) = false
      have hcap : (((⟨1, by omega⟩ : Fin 2).val == 0)) = false := by decide
      rw [hcap, nvNext_cap_false]
      exact ih
    · rw [show step (cutStateAt pins (resetState cont) n) (pins n)
          = resetChip (cutStateAt pins (resetState cont) n) (pins n) from by simp [step, hact]]
      have hS : streamAt (resetChip (cutStateAt pins (resetState cont) n) (pins n)) 1
          = Stream.resetState := by simp [streamAt, resetChip, resetState]
      rw [hS]
      rfl

/-- `ldModeInv` up to a bounded horizon, from the quietness premise only below
it. -/
theorem ldModeInv_upto (pins : Nat → Machine.PinIn) (cont : Contents) (N : Nat)
    (hq : ∀ n < N, stream_mode_quiet (cutStateAt pins (resetState cont) n) (pins n)) :
    ∀ n, n ≤ N → ldModeInv (cutStateAt pins (resetState cont) n) := by
  intro n hn
  induction n with
  | zero => exact ldModeInv_reset cont
  | succ n ih =>
    rw [cutStateAt_succ]
    exact ldModeInv_step _ _ (ih (by omega)) (hq n (by omega))

/-- `LandingStream` up to a bounded horizon. -/
theorem landingStream_upto (pins : Nat → Machine.PinIn) (cont : Contents) (N : Nat)
    (hldm : ∀ j, j ≤ N → ldModeInv (cutStateAt pins (resetState cont) j)) :
    ∀ n, n ≤ N → LandingStream (cutStateAt pins (resetState cont) n) := by
  intro n hn
  induction n with
  | zero => exact landingStream_reset cont
  | succ n ih =>
    rw [cutStateAt_succ]
    exact landingStream_step _ _ (inv_trace pins cont n) (hldm n (by omega))

/-- The mode/shape invariant up to a bounded horizon. -/
theorem streamShapeInv_upto (pins : Nat → Machine.PinIn) (cont : Contents) (N : Nat)
    (hq : ∀ n < N, stream_mode_quiet (cutStateAt pins (resetState cont) n) (pins n)) :
    ∀ n, n ≤ N → streamShapeInv (cutStateAt pins (resetState cont) n) := by
  intro n hn
  induction n with
  | zero => exact streamShapeInv_reset cont
  | succ n ih =>
    rw [cutStateAt_succ]
    exact streamShapeInv_step _ _ (ih (by omega)) (hq n (by omega))

/-! ## 5. Bounded and unbounded refinement -/

/-- One bounded step of the refinement: from `ChipRel` and the carried
invariants at index `n` and the machine premise at `n`, everything holds at
`n + 1`.  The machine premise is used twice: its host half feeds
`chip_step_refines'` directly, and both halves feed `PinPremises` once the
successor relation is available. -/
theorem trace_refines_step (pins : Nat → Machine.PinIn) (cont : Contents)
    (tables : Tables) (initial : InitialConditions cont) (n : Nat)
    (hrel : ChipRel (cutStateAt pins (resetState cont) n)
      (machineStateAt pins (absChip (resetState cont)) n))
    (hcap : CapInv (cutStateAt pins (resetState cont) n)
      (machineStateAt pins (absChip (resetState cont)) n))
    (hrelX : StreamRelX (cutStateAt pins (resetState cont) n)
      (machineStateAt pins (absChip (resetState cont)) n))
    (hldm : ldModeInv (cutStateAt pins (resetState cont) n))
    (hls : LandingStream (cutStateAt pins (resetState cont) n))
    (hshape : streamShapeInv (cutStateAt pins (resetState cont) n))
    (hprem : MachPinPremises (machineStateAt pins (absChip (resetState cont)) n) (pins n)) :
    ChipRel (cutStateAt pins (resetState cont) (n + 1))
        (machineStateAt pins (absChip (resetState cont)) (n + 1)) ∧
      CapInv (cutStateAt pins (resetState cont) (n + 1))
        (machineStateAt pins (absChip (resetState cont)) (n + 1)) ∧
      StreamRelX (cutStateAt pins (resetState cont) (n + 1))
        (machineStateAt pins (absChip (resetState cont)) (n + 1)) ∧
      ldModeInv (cutStateAt pins (resetState cont) (n + 1)) ∧
      LandingStream (cutStateAt pins (resetState cont) (n + 1)) ∧
      streamShapeInv (cutStateAt pins (resetState cont) (n + 1)) := by
  let s := cutStateAt pins (resetState cont) n
  let m := machineStateAt pins (absChip (resetState cont)) n
  let pin := pins n
  have hrelS : ChipRel s m := hrel
  have hsize : m.cfg.img.size = Machine.Util.cfgSize :=
    trace_cfg_size pins (absChip (resetState cont)) initial.cfgSize n
  have hinv : Inv s := inv_trace pins cont n
  have hspacing : host_sck_spacing s pin := host_sck_spacing_of_mach s m pin hrelS hprem
  have hrel' : ChipRel (step s pin) (Machine.step m pin) :=
    chip_step_refines' s m pin hrelS hinv (absInv_trace pins cont n)
      (execInv_trace pins cont n) (hostPinInv_trace pins cont n) hldm
      (landingP0_trace pins cont initial.ramOwner n) hls
      (laneInv_trace pins cont initial.ramOwner n) hcap hshape hrelX tables hspacing
      (PremiseWire.cwH19_trace pins cont n) (WindowWire.windowQuiet_trace pins cont n)
      hsize (maskedZero_release_trace pins cont n m hrelS)
  have hpremises : PinPremises s pin :=
    pinPremises_of_mach s m pin hrelS hrel' (streamOne_nv_false pins cont n) hprem
  have hq : stream_mode_quiet s pin := hpremises.streamModeQuiet
  exact ⟨hrel', capInv_step_of_premises s m pin hrelS hinv hls hcap tables hq,
    streamRelX_step s m pin hrelS hinv hls tables hrelX hldm hq,
    ldModeInv_step s pin hldm hq,
    landingStream_step s pin hinv hldm,
    streamShapeInv_step s pin hshape hq⟩

/-- **Bounded whole-chip refinement with machine-side premises.**  The carried
relation and invariants hold at every index up to the horizon `N`. -/
theorem trace_refines_upto_all (pins : Nat → Machine.PinIn) (cont : Contents)
    (tables : Tables) (initial : InitialConditions cont) (N : Nat)
    (env : ∀ n < N, MachPinPremises
      (machineStateAt pins (absChip (resetState cont)) n) (pins n)) :
    ∀ n, n ≤ N →
      ChipRel (cutStateAt pins (resetState cont) n)
          (machineStateAt pins (absChip (resetState cont)) n) ∧
        CapInv (cutStateAt pins (resetState cont) n)
          (machineStateAt pins (absChip (resetState cont)) n) ∧
        StreamRelX (cutStateAt pins (resetState cont) n)
          (machineStateAt pins (absChip (resetState cont)) n) ∧
        ldModeInv (cutStateAt pins (resetState cont) n) ∧
        LandingStream (cutStateAt pins (resetState cont) n) ∧
        streamShapeInv (cutStateAt pins (resetState cont) n) := by
  intro n hn
  induction n with
  | zero =>
    exact ⟨rel_reset cont initial.maskedZero, capInv_reset cont,
      streamRelX_reset cont (absChip (resetState cont)), ldModeInv_reset cont,
      landingStream_reset cont, streamShapeInv_reset cont⟩
  | succ n ih =>
    obtain ⟨hrel, hcap, hrelX, hldm, hls, hshape⟩ := ih (by omega)
    rw [cutStateAt_succ, machineStateAt_succ]
    exact trace_refines_step pins cont tables initial n hrel hcap hrelX hldm hls hshape
      (env n (by omega))

/-- **Bounded whole-chip refinement** (`trace_refines'_all` for a finite
horizon).  Premises are required only below `N`; the relation holds at every
index up to `N`. -/
theorem trace_refines_upto (pins : Nat → Machine.PinIn) (cont : Contents)
    (tables : Tables) (initial : InitialConditions cont) (N : Nat)
    (env : ∀ n < N, MachPinPremises
      (machineStateAt pins (absChip (resetState cont)) n) (pins n)) :
    ∀ n, n ≤ N →
      ChipRel (cutStateAt pins (resetState cont) n)
        (machineStateAt pins (absChip (resetState cont)) n) :=
  fun n hn => (trace_refines_upto_all pins cont tables initial N env n hn).1

/-- **The contract theorem.**  Machine-side pin premises below the horizon
imply that the cut drives exactly the machine's pins at every index up to it
(`pins_of_rel`, the `uo_out`/`uio_out`/`uio_oe` triple including IRQ and MISO).
-/
theorem chip_pins_upto (pins : Nat → Machine.PinIn) (cont : Contents)
    (tables : Tables) (initial : InitialConditions cont) (N : Nat)
    (env : ∀ n < N, MachPinPremises
      (machineStateAt pins (absChip (resetState cont)) n) (pins n)) :
    ∀ n, n ≤ N →
      pinsOf (cutStateAt pins (resetState cont) n) =
        Machine.pinsOut (machineStateAt pins (absChip (resetState cont)) n) :=
  fun n hn => pins_of_rel (trace_refines_upto pins cont tables initial N env n hn)

/-- **Unbounded corollary**: with the machine-side premises at every cycle, the
cut drives the machine's pins at every cycle. -/
theorem chip_pins_all (pins : Nat → Machine.PinIn) (cont : Contents)
    (tables : Tables) (initial : InitialConditions cont)
    (env : ∀ n, MachPinPremises
      (machineStateAt pins (absChip (resetState cont)) n) (pins n)) :
    ∀ n, pinsOf (cutStateAt pins (resetState cont) n) =
      Machine.pinsOut (machineStateAt pins (absChip (resetState cont)) n) :=
  fun n => chip_pins_upto pins cont tables initial n (fun j _ => env j) n (Nat.le_refl n)

/-! ## 6. Non-vacuity

Two concrete witnesses: the bare power-on machine state, and the first cycle of
the existing idle witness trace (`ChipCut.trace_premises_satisfiable`) read on
the machine side.  In both, no host landing or acknowledgement is armed, and
both streams are idle (`LD = RQ = NV = PV = 0`, and the reset step leaves
`PV = 0`), so the quietness implication is vacuous whatever the (zero)
configuration decodes to.  Later cycles of the idle witness are not checked:
its single active cycle makes `machineStateAt` reduce a full `Machine.runStep`
(arbitration, move fabric, configuration decode through `Config.zero`'s
`ByteArray`), which kernel `decide` does not handle in reasonable time.  The
predicate's satisfiability, and `machPinPremisesB_sound` with the trace
theorems above, are what the check establishes. -/

/-- `machPinPremisesB` holds on the power-on state with reset asserted. -/
theorem machPinPremisesB_init :
    machPinPremisesB Machine.State.init ⟨0, 0, false⟩ = true := by
  decide

/-- The pin trace that holds reset asserted for ever. -/
def heldResetPins (_ : Nat) : Machine.PinIn := ⟨0, 0, false⟩

/-- **Non-vacuity on the machine trace.**  The machine trace started from the
canonical abstraction of the cut's reset state, with reset held, satisfies the
computable premise at its first cycle.  This is the from-reset start of the
existing idle witness (`ChipCut.trace_premises_satisfiable`), read on the
machine side; later cycles of that witness raise a stream request at the one
active cycle, whose `machineStateAt` step is a full `runStep` (arbitration and
configuration decode) that kernel `decide` is not prepared to reduce, so the
check stops at the cheap reset prefix. -/
theorem machPinPremisesB_reset_trace :
    machPinPremisesB
      (machineStateAt heldResetPins (absChip (resetState Contents.init)) 0)
      (heldResetPins 0) = true := by
  decide

end Metronome.E2E
