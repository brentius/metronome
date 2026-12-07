import Metronome.E2E.Protocols.UartRx

/-!
# Exploration: measured baud-error tolerance of the UART receiver

Run: `lake env lean --run e2e/UartRxExplore.lean`

Prints, from the already-run prefix, whether the scenario predicate holds for probes on the sender bit period
(thousandths of the nominal 520 5/6 cycles): the two host-mailbox read-backs, and whether every machine
next-state premise is true. Then searches, per byte and one permille at a time, for the first failing period
below the proved 950 and above the proved 1050.

The bytes `FE` and `FF` are degenerate for this measurement: every data bit is 1, and the idle line is also 1,
so the receiver still delivers the byte far outside the range where its sampling grid is actually aligned with
the sender's bits. For those two bytes the search uses a fixed ladder and reports the observed result; the
strictest bytes are `00 01 55` (and `80 AA` next). Not part of any proof.
-/

open Metronome.E2E Metronome.Machine
open Metronome.E2E.Protocols.UartRx

/-- One probe from the already-run prefix: `ok`, `HOSTSTAT`, `HOSTOUT`, and whether every next-state premise
holds on the body. -/
def probe (r0 : List Pins × List Bool × Metronome.Machine.State) (a : Param) :
    (Bool × List Nat × List Nat × Bool) :=
  let r := passL machPinPremisesB2 (body a) r0.2.2
  let samples := r0.1 ++ r.1
  (scenario.okL a samples,
   Expect.hostRead (pre.length + statOffset a) 1 samples,
   Expect.hostRead (pre.length + outOffset a) 1 samples,
   r.2.1.all id)

def showProbe (r0 : List Pins × List Bool × Metronome.Machine.State) (a : Param) : IO Unit := do
  let r := probe r0 a
  IO.println s!"byte={a.byte} permille={a.permille} gap={a.gap}: stat={r.2.1} out={r.2.2.1} \
premises={r.2.2.2} ok={r.1}"

/-- Descend from `950` while the receiver is still correct; print every probe and stop at the first failure
(or at the floor `900`). -/
partial def descend (r0 : List Pins × List Bool × Metronome.Machine.State) (b p : Nat) : IO Unit := do
  if p < 900 then return
  let a : Param := ⟨b, p, 137⟩
  let r := probe r0 a
  IO.println s!"  low  byte={b} permille={p}: ok={r.1} premises={r.2.2.2} stat={r.2.1} out={r.2.2.1}"
  if r.1 then descend r0 b (p - 1)

/-- Ascend from `1050` while the receiver is still correct; print every probe and stop at the first failure
(or at the ceiling `1080`). -/
partial def ascend (r0 : List Pins × List Bool × Metronome.Machine.State) (b p : Nat) : IO Unit := do
  if p > 1080 then return
  let a : Param := ⟨b, p, 137⟩
  let r := probe r0 a
  IO.println s!"  high byte={b} permille={p}: ok={r.1} premises={r.2.2.2} stat={r.2.1} out={r.2.2.1}"
  if r.1 then ascend r0 b (p + 1)

def main : IO Unit := do
  let r0 := passL machPinPremisesB2 pre startState
  IO.println s!"pre length = {pre.length}, prefix premises all = {r0.2.1.all id}"
  IO.println s!"scenario: {scenario.params.length} parameters, N = {scenario.N}"
  IO.println "--- sanity grid (proved range ends and middle) ---"
  for b in sweepBytes do
    for p in [950, 1000, 1050] do
      showProbe r0 ⟨b, p, 137⟩
  IO.println "--- first failing period below 950 (one permille steps from 950) ---"
  for b in [0x00, 0x01, 0x55, 0x80, 0xAA] do
    descend r0 b 950
  IO.println "--- degenerate bytes (data bits and idle are both 1): ladder ---"
  for b in [0xFE, 0xFF] do
    for p in [950, 930, 910, 900] do
      showProbe r0 ⟨b, p, 137⟩
  IO.println "--- first failing period above 1050 (one permille steps from 1050) ---"
  for b in [0x00, 0x01, 0x55, 0x80, 0xAA] do
    ascend r0 b 1050
  IO.println "--- degenerate bytes: ladder above 1050 ---"
  for b in [0xFE, 0xFF] do
    for p in [1060, 1100, 1200] do
      showProbe r0 ⟨b, p, 137⟩
  IO.println "--- start phase variants at the nominal rate (proved: four bytes x six gaps) ---"
  for b in [0x00, 0x55, 0xAA, 0xFF] do
    for g in phaseGaps do
      showProbe r0 ⟨b, 1000, g⟩
