import Metronome.E2E.UartTxFast

/-!
# Discharged computation: bytes 0..63, real next-state premise checker, shared prefix

Slice 0 of the 256-byte parameter space (`val / 64 = 0`), from the machine start state: the 14,776-cycle shared
prefix once, then 64 tails of 8,462 cycles each, with `machPinPremisesB2` (the step computed once per cycle).
With `precompileModules` (lakefile) a slice takes ~20 s; through the IR interpreter it took ~1-3.4 ms/cycle. Evidence:
`data/raw/lean_e2e_fast_20261126/`.
-/

namespace Metronome.E2E

namespace UartTx

/-- Bytes 0..63 pass the factored check with the real next-state premise checker. -/
theorem checkSliceFast0 :
    (specSlice 0).checkFactored start machPinPremisesB2 preStim P = true := by native_decide

end UartTx

end Metronome.E2E
