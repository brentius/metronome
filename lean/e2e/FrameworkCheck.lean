import Metronome.E2E.Protocols.UartTx
/-! Framework sanity checks: axioms of the framework UART theorem, and planted faults that must make the checker fail.
Run: `lake env lean --run e2e/FrameworkCheck.lean` -/
open Metronome.E2E Metronome.E2E.Protocols.UartTx

#print axioms Scenario.chip
#print axioms uart_tx

/-- Wrong expectation: the frame of `b + 1`. -/
def wrongByte : Scenario (Fin 256) := { scenario with params := [0x00, 0xA5, 0x5A], okL := fun b s => scenario.okL (b + 1) s }
/-- Wrong baud: 9 beats of 522. -/
def wrongBaud : Scenario (Fin 256) := { scenario with params := [0x00, 0xA5, 0x5A], okL := fun b s => Expect.asyncFrame (Expect.out 2) 1 14916 2600 (Expect.uartLevels 8 b.val) (Expect.rotations [522] 10) s }
/-- Stimulus fault: the byte is written to the wrong address (0x2405), so nothing is sent. -/
def wrongAddr : Scenario (Fin 256) := { scenario with params := [0x00, 0xA5, 0x5A], pre := Stim.boot UartTxImage.writes ++ Stim.writeHead 0x2405 }
def sample : Scenario (Fin 256) := { scenario with params := [0x00, 0xA5, 0x5A] }

def main : IO Unit := do
  IO.println s!"sample    {sample.check startState machPinPremisesB2} (expect true)"
  IO.println s!"wrongByte {wrongByte.check startState machPinPremisesB2} (expect false)"
  IO.println s!"wrongBaud {wrongBaud.check startState machPinPremisesB2} (expect false)"
  IO.println s!"wrongAddr {wrongAddr.check startState machPinPremisesB2} (expect false)"
