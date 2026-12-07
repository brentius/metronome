import Metronome.E2E.UartTxFast

/-!
# Discharged computation: bytes 192..255, real next-state premise checker, shared prefix

Slice 3 of the 256-byte parameter space (`val / 64 = 3`), from the machine start state. See `UartTxFastB0.lean`.
-/

namespace Metronome.E2E

namespace UartTx

/-- Bytes 192..255 pass the factored check with the real next-state premise checker. -/
theorem checkSliceFast3 :
    (specSlice 3).checkFactored start machPinPremisesB2 preStim P = true := by native_decide

end UartTx

end Metronome.E2E
