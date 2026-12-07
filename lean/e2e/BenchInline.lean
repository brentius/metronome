import Metronome.E2E.UartTx

/-! Is the compiled machine step slow because of inlining? Compare a direct `Machine.step` loop with a
`@[noinline]` wrapper, on a running state (rq = 1). -/

open Metronome.E2E Metronome.E2E.UartTx

def s1 : Metronome.Machine.State :=
  Metronome.Machine.step (Metronome.Machine.step start Spi.idlePin) Spi.idlePin

@[noinline] def stepNoInline : Metronome.Machine.State → Metronome.Machine.PinIn → Metronome.Machine.State :=
  Metronome.Machine.step

def directRun : Metronome.Machine.State :=
  (List.range 4000).foldl (fun s _ => Metronome.Machine.step s Spi.idlePin) s1

theorem directRunOk : directRun.ctrl.inb.toNat = 0 := by native_decide

def noInlineRun : Metronome.Machine.State :=
  (List.range 4000).foldl (fun s _ => stepNoInline s Spi.idlePin) s1

theorem noInlineRunOk : noInlineRun.ctrl.inb.toNat = 0 := by native_decide
