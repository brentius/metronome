import MetronomeV5.Lct

set_option autoImplicit false

namespace MetronomeV5.Lct

open Gen.TtUmBrentiusMetronome

theorem check_ok : scenario.check system init = true := by native_decide

/-- The stuffed and illegal waveforms differ at the missing transition. The
one-byte SPI readback is 0xFE for the stuffed sequence and 0x7E for the illegal
sequence. LCTERR remains set across a TAPMISS-only W1C in the illegal case and
clears after its own W1C. The stuffed case reports zero at all three reads. -/
theorem lct_end_to_end (stuffed : Bool) :
    scenario.okL stuffed (scenario.trace system stuffed init) = true :=
  scenario.holds system init check_ok stuffed (by cases stuffed <;> simp [scenario])

end MetronomeV5.Lct
