import Metronome.E2E.Digest
import Metronome.E2E.Images.UartTx

/-!
# The execution digest on the proved UART-TX image

`Digest.lean` gives the algebra of SPEC_V2 §12.2 and the bounded refinement against `Machine.misrNext`. This module
uses it on the **proven** program (`code/host2/examples/uart_tx.mas`, the same image `Protocols/UartTx.lean` checks)
with a schedule that makes the digest window exact:

* Reset, load the image over SPI, then write `0x03` to `DBG.MCTL` (0x2461) to clear and enable the digest.
* `CTRL.HOSTIN` (0x2404) write of the parameter byte `b`: one 8N1 frame on O8 (`uo_out[2]`).
* Allow 8,000 idle cycles after the write transaction for the UART frame.
* Write `0x00` to `DBG.MCTL` so `MISR` holds its value.
* the four `DBG.MISR` bytes (0x2464..0x2467, little endian) read back over the same host link.

The expected value in `okL` is `Digest.run 0` over the 9,064 output-register
words reconstructed from `(uo_out, uio_out, uio_oe)` in `[lo, hi)`.
`okL` also checks 8N1 framing with this fixture's exact prelude.

`digest_machine` equates the executable machine's `MISR` at `hi` with the
same fold. `known_signatures` pins the three golden values for board readback.
-/

namespace Metronome.E2E.Protocols.Digest

open Metronome.Machine

/-- `DBG.MCTL`: bit 0 `MEN`, bit 1 clears `M` (SPEC_V2 §12.2). -/
def mctlAddr : Nat := 0x2461

/-- `DBG.MISR`, four bytes, little endian (SPEC_V2 §12.2). -/
def misrAddr : Nat := 0x2464

/-- `CTRL.HOSTIN`, the UART image's payload mailbox. -/
def hostinAddr : Nat := 0x2404

/-- Idle cycles between the `HOSTIN` write and the `MCTL = 0` write: the frame ends by ~7,900 cycles after it. -/
def tail : Nat := 8000

/-- Idle cycles after the MISR read. -/
def trail : Nat := 64

/-- The bytes of one `Stim.write`: lead (8) + three header bytes (384) + one data byte (128) + tail (12). -/
def writeLen : Nat := 532

/-- The 115,200 baud beat pattern of line 0 at 60 MHz (`inc = 6`, `mod = 3125`), as `Protocols/UartTx.beats`. -/
def beats : List Nat := [521, 521, 521, 521, 521, 520]

/-- Reset, the UART image, the `MCTL = 0x03` (clear + enable) write, then the header of the `HOSTIN` write. -/
def pre : List PinIn :=
  Stim.boot UartTxImage.writes ++ Stim.write mctlAddr [0x03] ++ Stim.writeHead hostinAddr

/-- The `MCTL = 0x00` (disable and hold) write and the MISR read, identical for every parameter. -/
def post : List PinIn :=
  Stim.idle tail ++ Stim.write mctlAddr [0x00] ++ Stim.hostRead misrAddr 4 ++ Stim.idle trail

/-- The parameter's payload write (the `HOSTIN` data byte and the transaction tail) and the fixed suffix. -/
def body (b : Fin 256) : List PinIn := Stim.writeData [b.val] ++ post

/-- The 8th SCK rising edge of the `MCTL = 0x03` write byte: 20 cycles before the end of that write transaction,
which is `writeHead hostinAddr` (392 cycles) before the end of `pre`. The chip registers the host write three cycles
after the edge. -/
def enableRise : Nat := (Stim.boot UartTxImage.writes).length + writeLen - 20

/-- The 8th SCK rising edge of the `MCTL = 0x00` write byte. -/
def disableRise : Nat := pre.length + (Stim.writeData [0]).length + tail + writeLen - 20

/-- First cycle whose `D` enters the digest (`MISR` is 0 here). -/
def lo : Nat := enableRise + 4

/-- One past the last cycle whose `D` enters the digest (`MISR` holds this value from here on). -/
def hi : Nat := disableRise + 4

/-- First idle cycle after the `HOSTIN` write transaction: where the 8N1 frame starts from. -/
def settle : Nat := pre.length + (Stim.writeData [0]).length

/-- First cycle of the `DBG.MISR` read stimulus. -/
def readStart : Nat := pre.length + (Stim.writeData [0]).length + tail + writeLen

/-- The horizon: the prefix, one body and the trailing idle cycles. -/
def N : Nat := pre.length + (body 0).length

/-- The expected signature of this scenario's own pin trace: the §12.2 fold over the window of `D` words that
`dataOfPins` reconstructs from the three output buses. -/
def expected (samples : List Pins) : Nat := Digest.run 0 (Digest.words lo hi samples)

/-- **The digest scenario.** For each payload byte: the 8N1 frame on O8 in this prelude *and* the four MISR bytes
equal the little-endian expected signature. -/
def scenario : Scenario (Fin 256) where
  params := [⟨0x00, by decide⟩, ⟨0x55, by decide⟩, ⟨0xFF, by decide⟩]
  pre := pre
  body := body
  N := N
  okL b samples :=
    Expect.asyncFrame (Expect.out 2) 1 settle 2600 (Expect.uartLevels 8 b.val) (Expect.rotations beats 10) samples &&
      (Expect.hostRead readStart 4 samples == Digest.bytesLE (expected samples))

/-- The actual SPI read equals the fold and the UART framing passes in the same run. -/
theorem digest_uart_tx (tables : ChipCut.Tables) :
    ∀ b ∈ scenario.params, scenario.okL b (scenario.chipTrace b) = true :=
  scenario.chip tables (by native_decide)

/-- Collect the pin samples and final state in one pass through the digest window. -/
def runWindow (b : Fin 256) : List Pins × List Bool × Machine.State :=
  passL (fun _ _ _ => true) ((pre ++ body b).take hi) startState

private theorem digest_machine_check :
    scenario.params.all (fun b =>
      let observed := runWindow b
      decide (observed.2.2.dbg.misr.toNat = expected observed.1)) = true := by
  native_decide

theorem digest_machine :
    ∀ b ∈ scenario.params,
      (runWindow b).2.2.dbg.misr.toNat = expected (runWindow b).1 := by
  intro b hb
  exact of_decide_eq_true ((List.all_eq_true.mp digest_machine_check) b hb)

/-- Golden signatures in stimulus payload order `00`, `55`, `FF`. -/
theorem known_signatures :
    scenario.params.map (fun b => expected (runWindow b).1)
      = [0x15309501, 0x3B0BB9E6, 0xE7972DB1] := by
  native_decide

end Metronome.E2E.Protocols.Digest
