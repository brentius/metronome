import Metronome.E2E.UartTxFast

/-!
# Discharged computation: bytes 64..127, real next-state premise checker, shared prefix

Slice 1 of the 256-byte parameter space (`val / 64 = 1`), from the machine start state. See `UartTxFastB0.lean`.
-/

namespace Metronome.E2E

namespace UartTx

/-- Bytes 64..127 pass the factored check with the real next-state premise checker. -/
theorem checkSliceFast1 :
    (specSlice 1).checkFactored start machPinPremisesB2 preStim P = true := by native_decide

end UartTx

end Metronome.E2E
