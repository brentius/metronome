import MetronomeV5.Mod2

set_option autoImplicit false

namespace MetronomeV5.Mod2

open Gen.TtUmBrentiusMetronome

theorem check_ok : scenario.check machine init = true := by native_decide

/-- Over the 100 cycles starting at the P0 rise, OUT8 produces four high cells
of 13 cycles with MOD2_SEL = 1 and 8 cycles with MOD2_SEL = 0. Each intervening
low cell lasts 8 cycles, with idle low after the final high cell. -/
theorem mod2_end_to_end (selected : Bool) :
    scenario.okL selected (scenario.trace machine init selected) = true :=
  scenario.holds machine init check_ok selected (by cases selected <;> simp [scenario])

end MetronomeV5.Mod2
