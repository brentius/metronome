import Metronome.E2E.Protocols.UartRx

/-!
# UART receiver instance: axioms and planted faults

Run: `lake env lean --run e2e/UartRxCheck.lean`

The real scenario on a sample of parameters (nominal and the two ends of the proved error range) is true; planted
faults must make the checker false. The framing test is reported honestly: the receiver drops a frame whose stop bit
samples low and leaves `OUTV` clear, and a checker that expects delivery is false while one that expects no delivery
is true.
-/

open Metronome.E2E Metronome.Machine
open Metronome.E2E.Protocols.UartRx

#check uart_rx
#print axioms uart_rx

/-- The delivery predicate of the scenario, with the expected status and byte as parameters. -/
def delivered (a : Param) (byte stat : Nat) (s : List Pins) : Bool :=
  Expect.hostRead (pre.length + statOffset a) 1 s == [stat] &&
    Expect.hostRead (pre.length + outOffset a) 1 s == [byte]

/-- A sample spanning the nominal rate and both ends of the proved error range. -/
def sampleParams : List Param :=
  [⟨0x00, 1000, 137⟩, ⟨0x55, 950, 137⟩, ⟨0xAA, 1050, 137⟩, ⟨0xFF, 1000, 401⟩]

def sample : Scenario Param := scenario.withParams sampleParams

/-- The framing tests at the nominal rate only: outside the middle of the range the stop-bit samples can fall before
the sender's stop bit (fast sender) or after it into the idle gap (slow sender), so rejection is not guaranteed
there. This is reported as a limit, not proved. -/
def framingParams : List Param :=
  [⟨0x00, 1000, 137⟩, ⟨0x55, 1000, 137⟩, ⟨0xAA, 1000, 137⟩, ⟨0xFF, 1000, 137⟩]

def framing : Scenario Param := scenario.withParams framingParams

/-- Wrong expectation: the byte is expected complemented. -/
def wrongByte : Scenario Param :=
  { sample with okL := fun a s => delivered a (a.byte ^^^ 0xFF) 0x02 s }

/-- Wrong expectation: `OUTV` is expected to be clear. -/
def wrongStatus : Scenario Param :=
  { sample with okL := fun a s => delivered a a.byte 0x00 s }

/-- The levels of one 8N1 frame with a configurable stop bit. -/
def levelsStop (b stop : Nat) : List Nat :=
  0 :: (List.range 8).map (fun i => (b >>> i) &&& 1) ++ [stop]

/-- One frame of `b` at the sender's period, with the stop bit level `stop`. -/
def frameWaveStop (a : Param) (stop : Nat) : List Nat :=
  let levels := levelsStop a.byte stop
  (List.range levels.length).flatMap fun k =>
    List.replicate (bitLen a.permille k) (levels.getD k 0)

/-- The frame with a short stop: high for the first two fifths of the stop bit, then low. -/
def frameWaveShortStop (a : Param) : List Nat :=
  let n := bitLen a.permille 9
  let data := (List.range 9).flatMap fun k =>
    List.replicate (bitLen a.permille k) ((levelsStop a.byte 1).getD k 0)
  data ++ List.replicate (2 * n / 5) 1 ++ List.replicate (n - 2 * n / 5) 0

/-- The body with a custom stop-bit level. -/
def bodyStop (a : Param) (stop : Nat) : List PinIn :=
  idleHigh a.gap ++ Stim.uio (frameWaveStop a stop) ++ idleHigh 300 ++
    Stim.hostRead hostStatAddr 1 ++ Stim.hostRead hostOutAddr 1

/-- The body with a short stop bit. -/
def bodyShortStop (a : Param) : List PinIn :=
  idleHigh a.gap ++ Stim.uio (frameWaveShortStop a) ++ idleHigh 300 ++
    Stim.hostRead hostStatAddr 1 ++ Stim.hostRead hostOutAddr 1

/-- Stimulus fault: the stop bit is low (a bad frame on the wire); a byte was expected. -/
def badStop : Scenario Param :=
  { framing with
    body := fun a => bodyStop a 0
    okL := fun a s => delivered a a.byte 0x02 s }

/-- The same bad frame, expecting the receiver to reject it (no byte, `OUTV` clear). -/
def badStopRejected : Scenario Param :=
  { framing with
    body := fun a => bodyStop a 0
    okL := fun a s => delivered a 0 0x00 s }

/-- Stimulus fault: a short stop bit (high for 40% of its nominal length, then low). -/
def shortStop : Scenario Param :=
  { framing with
    body := fun a => bodyShortStop a
    okL := fun a s => delivered a a.byte 0x02 s }

/-- The same short-stop frame, expecting rejection. -/
def shortStopRejected : Scenario Param :=
  { framing with
    body := fun a => bodyShortStop a
    okL := fun a s => delivered a 0 0x00 s }

/-- Outside the measured tolerance: a sender 6% slow (the stop-bit samples fall into the last data bit). -/
def slow6 : Scenario Param := scenario.withParams [⟨0x55, 1060, 137⟩]

/-- Outside the measured tolerance: a sender 6% fast. -/
def fast6 : Scenario Param := scenario.withParams [⟨0x55, 940, 137⟩]

/-- Well outside the measured tolerance: a sender 8% slow. -/
def slow8 : Scenario Param := scenario.withParams [⟨0x55, 1080, 137⟩]

/-- Well outside the measured tolerance: a sender 8% fast. -/
def fast8 : Scenario Param := scenario.withParams [⟨0x55, 920, 137⟩]

def main : IO Unit := do
  IO.println s!"scenario: {scenario.params.length} parameters, pre = {pre.length}, N = {scenario.N}"
  IO.println s!"sample (nominal and both ends) {sample.check startState machPinPremisesB2} (expect true)"
  IO.println s!"wrongByte                       {wrongByte.check startState machPinPremisesB2} (expect false)"
  IO.println s!"wrongStatus                     {wrongStatus.check startState machPinPremisesB2} (expect false)"
  IO.println s!"bad stop, byte expected         {badStop.check startState machPinPremisesB2} (expect false)"
  IO.println s!"bad stop, rejection expected    {badStopRejected.check startState machPinPremisesB2} (expect true)"
  IO.println s!"short stop, byte expected       {shortStop.check startState machPinPremisesB2} (expect false)"
  IO.println s!"short stop, rejection expected  {shortStopRejected.check startState machPinPremisesB2} (expect true)"
  IO.println s!"sender 6% slow (0x55)           {slow6.check startState machPinPremisesB2} (measured false)"
  IO.println s!"sender 6% fast (0x55)           {fast6.check startState machPinPremisesB2} (measured false)"
  IO.println s!"sender 8% slow (0x55)           {slow8.check startState machPinPremisesB2} (measured false)"
  IO.println s!"sender 8% fast (0x55)           {fast8.check startState machPinPremisesB2} (measured false)"

