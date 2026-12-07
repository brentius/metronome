import Metronome.E2E.UartTx

/-! Is `native_decide` compiled? A pure arithmetic loop and the machine pass (cheap premise). -/

open Metronome.E2E Metronome.E2E.UartTx Metronome.Machine

def premTrue : State → PinIn → Bool := fun _ _ => true

def idleStim : Nat → PinIn := fun _ => Spi.idlePin

def sumN (n : Nat) : Nat := (List.range n).foldl (fun a x => a + x) 0

theorem sumFast : sumN 1000000 = 499999500000 := by native_decide

def passLen : Nat := (pass premTrue idleStim horizon 0 start).1.length

theorem passLenOk : passLen = 22717 := by native_decide
