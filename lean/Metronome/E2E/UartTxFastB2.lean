import Metronome.E2E.UartTxFast

/-!
# Discharged computation: bytes 128..191, real next-state premise checker, shared prefix

Slice 2 of the 256-byte parameter space (`val / 64 = 2`), from the machine start state. See `UartTxFastB0.lean`.
-/

namespace Metronome.E2E

namespace UartTx

/-- Bytes 128..191 pass the factored check with the real next-state premise checker. -/
theorem checkSliceFast2 :
    (specSlice 2).checkFactored start machPinPremisesB2 preStim P = true := by native_decide

end UartTx

end Metronome.E2E
