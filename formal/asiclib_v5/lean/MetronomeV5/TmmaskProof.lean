import MetronomeV5.Tmmask

/-!
# Metronome v5 TMMASK: the end-to-end theorem on the RTL-generated model

`check_ok` runs `Scenario.check` (both TMMASK values, 8,267 cycles each) on the
model generated from the v5 RTL by `asiclib gen`, by `native_decide`;
`Scenario.holds` (ASIClib, kernel-checked) turns it into a statement about every
parameter's pin trace; `tmmask_end_to_end` restates it field by field.
-/

set_option autoImplicit false

namespace MetronomeV5.Tmmask

open Gen.TtUmBrentiusMetronome ASIClib

/-- The checker passes on the generated v5 model, from its reset-free initial state. -/
theorem check_ok : scenario.check machine init = true := by native_decide

/-- **The scenario holds on the RTL-generated machine** for both TMMASK values. -/
theorem tmmask_rtl : ∀ tmmask ∈ scenario.params,
    scenario.okL tmmask (scenario.trace machine init tmmask) = true :=
  scenario.holds machine init check_ok

/-- What the checker decodes from the pins of the RTL-generated machine. -/
def obsOf (tmmask : Bool) : Obs := observe (scenario.trace machine init tmmask)

/-- Unfolding lemmas over free variables (no trace is ever evaluated). -/
theorem params_eq : scenario.params = [false, true] := rfl
theorem okL_eq (tmmask : Bool) (tr : List Output) :
    scenario.okL tmmask tr = (tr.length == N && spec tmmask (observe tr)) := rfl

/-- **TMMASK, end to end at the pins.** For either value of `LINE0.T0EDGE[7]`
written over SPI, on the generated v5 RTL model driven by the scenario's pin
waveform: the SPI read of `LRT0.STAT` on MISO returns TAPMISS = ¬TMMASK,
`CTRL.ERRSUM[2]` agrees, `CTRL.ID = 0xA2`, a W1C leaves `LRT0.STAT = 0`, and
`uio_oe` stays 0 on every cycle of the 8,267-cycle horizon. -/
theorem tmmask_end_to_end (tmmask : Bool) :
    (obsOf tmmask).statBefore = [if tmmask then 0 else 1] ∧
    (obsOf tmmask).ctrl.getD 7 0 = 0xA2 ∧
    ((obsOf tmmask).ctrl.getD 8 0 / 4) % 2 = (if tmmask then 0 else 1) ∧
    (obsOf tmmask).statAfter = [0] ∧
    (obsOf tmmask).oeQuiet = true := by
  have h := tmmask_rtl tmmask (by rw [params_eq]; cases tmmask <;> simp)
  rw [okL_eq, Bool.and_eq_true] at h
  have h' : spec tmmask (obsOf tmmask) = true := h.2
  generalize obsOf tmmask = o at h' ⊢
  simp only [spec, tapmissWant, Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h'
  exact ⟨h1, h3, h4, h5, h6⟩

end MetronomeV5.Tmmask
