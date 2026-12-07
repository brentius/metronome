import Metronome.E2E.Kit
import Metronome.E2E.Images.UartTx

/-!
# UART TX on the framework

The same protocol as `Metronome.E2E.UartTx` (`code/host2/examples/uart_tx.mas`, 115,200 baud 8N1 on O8 =
`uo_out[2]`, all 256 bytes), written as a `Scenario`: data only, one `native_decide`, no `opaque` constants and no
per-protocol lemmas. Compare `UartTx.lean` + `UartTxFast*.lean` + `UartTxSpec.lean`.

* boot: reset pulse, the SPI load of the image, 8 idle cycles; then the head of a host write to `CTRL.HOSTIN`
  (0x2404). That is the shared prefix (14,776 cycles).
* body of byte `b`: the data byte and the end of the transaction (140 cycles), so the write completes at 14,916.
* expected: O8 idles high from 14,916, the start bit appears within 2,600 cycles, then start + 8 data bits LSB first
  + stop with the ten beat lengths of one rotation of the 115,200 baud pattern (521 ×5, 520), then high to 23,238.
-/

namespace Metronome.E2E.Protocols.UartTx

open Metronome.Machine

/-- The 115,200 baud beat pattern of line 0 at 60 MHz (`inc = 6`, `mod = 3125`). -/
def beats : List Nat := [521, 521, 521, 521, 521, 520]

/-- **The UART TX scenario.** -/
def scenario : Scenario (Fin 256) where
  params := List.finRange 256
  pre := Stim.boot UartTxImage.writes ++ Stim.writeHead 0x2404
  body b := Stim.writeData [b.val]
  N := 23238
  okL b := Expect.asyncFrame (Expect.out 2) 1 14916 2600 (Expect.uartLevels 8 b.val) (Expect.rotations beats 10)

/-- **UART TX end to end, on the framework.** For every byte `b`, the RTL-extracted cut, started from power-on and
driven by the image load and an SPI write of `b` to `CTRL.HOSTIN`, puts the 8N1 frame of `b` on O8. -/
theorem uart_tx (tables : ChipCut.Tables) :
    ∀ b ∈ scenario.params, scenario.okL b (scenario.chipTrace b) = true :=
  scenario.chip tables (by native_decide)

end Metronome.E2E.Protocols.UartTx
