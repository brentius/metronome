import Metronome.E2E.Protocols.I2c

/-!
# I2C closed-loop instance: axioms and planted faults

Run: `lake env lean --run e2e/I2cCheck.lean` (from `lean/`).

The real loop on a sample of data bytes is true; planted faults must make the same checker false. Every check below
uses the real next-state premise checker (`machPinPremisesB2`) on every cycle, so a `false` is an `okL` failure, not
a premise failure. The final two lines exercise the address-NACK predicate in both directions.
-/

open Metronome.E2E Metronome.Machine
open Metronome.E2E.Protocols.I2c

#check i2c
#print axioms i2c
#check i2c_nack
#print axioms i2c_nack

/-- Two data bytes for the real check. -/
def sample : List (Fin 256) := [0x00, 0xA5]

/-- One data byte for the fault checks. -/
def one : List (Fin 256) := [0x00]

/-- The real loop on the sample. -/
def real : Loop (Fin 256) (List PinIn × Tgt) := base.withParams sample

/-- Planted fault 1: the target never acknowledges (it cannot match the address). -/
def neverAck : Loop (Fin 256) (List PinIn × Tgt) :=
  { base.withParams one with peer := fun b => peer b { nack := true } }

/-- Planted fault 2: the predicate expects the next data byte. -/
def wrongData : Loop (Fin 256) (List PinIn × Tgt) :=
  { base.withParams one with okL := fun b s => okL (b + 1) s }

/-- Planted fault 3: the target captures the bits on the SCL falling edge, where the controller has not yet
changed SDA. -/
def wrongEdge : Loop (Fin 256) (List PinIn × Tgt) :=
  { base.withParams one with peer := fun b => peer b { fallEdge := true } }

/-- The NACK predicate applied to the acknowledging transaction (it must be false). -/
def nackOnReal : Loop (Fin 256) (List PinIn × Tgt) :=
  { base.withParams one with okL := nackOkL }

def main : IO Unit := do
  IO.println s!"loop: {loop.params.length} parameters, pre = {loop.pre.length}, N = {loop.N}, \
    body = {(body 0).length}"
  IO.println s!"real (0x00, 0xA5)          {real.check startState machPinPremisesB2} (expect true)"
  IO.println s!"target never ACKs          {(neverAck.diagnose).map (fun (ok, prem, _) => (ok, prem))} \
    (expect ok = false, prem = none)"
  IO.println s!"wrong expected data        {(wrongData.diagnose).map (fun (ok, prem, _) => (ok, prem))} \
    (expect ok = false, prem = none)"
  IO.println s!"target captures wrong edge {(wrongEdge.diagnose).map (fun (ok, prem, _) => (ok, prem))} \
    (expect ok = false, prem = none)"
  IO.println s!"NACK predicate on ACK run  {(nackOnReal.diagnose).map (fun (ok, prem, _) => (ok, prem))} \
    (expect ok = false, prem = none)"
  IO.println s!"address-NACK run           {nackLoop.check startState machPinPremisesB2} (expect true)"
