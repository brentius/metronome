import Metronome.E2E.UartTxFastAll

/-!
# The UART end-to-end theorem in transparent terms

`UartTx.lean` declares the shared prefix array, its length, the stimulus segment lengths, the wait bound and the
horizon `opaque`, so the compiled checker evaluates the prefix once and the kernel never unfolds it. An `opaque`
constant is logically unspecified, so on its own `uart_tx_chip_all` would be a statement about *some* waveform of
*some* length. This file pins each of them to a transparent value with one `native_decide` equation (the same compiler
trust the instance checks already use) and restates the theorem with ordinary definitions and numerals only:

* `stimT b`: reset pulse + the SPI load of the image (`Spi.spiLoad image`, transparent) + 8 idle cycles + an SPI
  write of `b` to `CTRL.HOSTIN` (0x2404), then idle;
* `okLT b`: O8 high from cycle 14,916 until a start bit within 2,600 cycles, then the exact 8N1 frame of `b` (start,
  eight data bits LSB first, full stop bit) with beat lengths from the 115,200 baud pattern, then high to the end;
* horizon 23,238 cycles.
-/

namespace Metronome.E2E

namespace UartTx

open Metronome.Machine

/-! ## The opaque constants, pinned -/

/-- The shared prefix as a transparent list: image load, idle gap, frame lead, then the command and address bytes of
the `CTRL.HOSTIN` write (`CS_N` still low). -/
def preludeList : List PinIn :=
  imageWave ++ Spi.idlePins idleWait ++ Spi.frameLead ++
    (Spi.bytePins Spi.halfPeriod 0x02 ++ Spi.bytePins Spi.halfPeriod 0x24 ++ Spi.bytePins Spi.halfPeriod 0x04)

theorem preludeArr_eq : preludeArr = preludeList.toArray := by native_decide
theorem preludeLen_eq : preludeLen = 14776 := by native_decide
theorem dataLen_eq : dataLen = 128 := by native_decide
theorem settle_eq : settle = 14916 := by native_decide
theorem maxWait_eq : maxWait = 2600 := by native_decide
theorem horizon_eq : horizon = 23238 := by native_decide

/-! ## Transparent stimulus and predicate -/

/-- The pin stimulus of byte `b`, with transparent definitions and numerals only. -/
def stimT (b : Fin 256) (n : Nat) : PinIn :=
  if n < 14776 then preludeList.toArray.getD n Spi.idlePin
  else if n < 14776 + 128 then Spi.bytePinAt Spi.halfPeriod b.val (n - 14776)
  else if n < 14916 then (Spi.frameTail Spi.halfPeriod).getD (n - 14776 - 128) Spi.idlePin
  else Spi.idlePin

/-- The output predicate with numerals for the settle point and the start-bit wait. -/
def okLT (b : Nat) (samples : List Pins) : Bool := okAt 14916 2600 b samples

theorem stim_eq_stimT : stim = stimT := by
  funext b n
  unfold stim stimT
  rw [preludeArr_eq, preludeLen_eq, dataLen_eq, settle_eq]

theorem okL'_eq_okLT : okL' = okLT := by
  funext b samples
  unfold okL' okLT
  rw [settle_eq, maxWait_eq]

/-! ## The theorem -/

/-- **UART TX end to end, transparent statement.** For every byte `b`, on the RTL-extracted cut started from the
power-on reset state, the pin trace driven by `stimT b` satisfies `okLT b` over 23,238 cycles: O8 carries the exact
115,200 baud 8N1 frame of `b`. -/
theorem uart_tx_chip (tables : ChipCut.Tables) (b : Fin 256) :
    okLT b.val ((List.range 23238).map fun n =>
      ChipCut.pinsOf (ChipCut.cutStateAt (stimT b) (ChipCut.resetState ChipCut.Contents.init) n)) = true := by
  have h := uart_tx_chip_all tables b
  have hN : spec.N = 23238 := horizon_eq
  have hok : spec.okL b = okLT b.val := by
    show okL' b.val = okLT b.val
    rw [okL'_eq_okLT]
  rw [hN, hok, stim_eq_stimT] at h
  exact h

end UartTx

end Metronome.E2E
