import Metronome.E2E.Protocols.I2c

/-!
# Exploring the I2C loop (`lake env lean --run e2e/I2cExplore.lean`)

Prints, for a few parameters, the closed-loop pin samples of the machine-side loop (`Loop.diagnose`), the decoded bus
(SCL rising edges, SDA changes while SCL is high, the bit levels sampled on those edges), the run lengths of the two
SCL levels, the open-drain discipline and the program's three host reads, so a failing `okL` can be attributed to the
peer, the stimulus or the predicate.
-/

open Metronome.E2E Metronome.E2E.Protocols.I2c Metronome.Machine

def sampleParams : List (Fin 256) := [0x00, 0xA5]

def main : IO Unit := do
  IO.println s!"pre = {loop.pre.length} cycles, body = {(body 0).length} cycles, N = {loop.N}"
  IO.println s!"txBytes 0xA5 = {(txBytes 0xA5).map (fun n => String.ofList (Nat.toDigits 16 n))}"
  IO.println s!"driveBits 0xA5 = {driveBits 0xA5}"
  IO.println s!"HOSTOUT read at {preLength + hostOutOffset 0}, HOSTSTAT at {preLength + hostStatOffset 0}, \
    RX at {preLength + rxOffset 0}"
  let l := loop.withParams sampleParams
  for (ok, prem, s) in l.diagnose do
    let rises := Expect.edges scl 0 s
    let changes := sdaHighChanges s
    let bits := Expect.sampleOnEdges scl sda 0 s
    IO.println ""
    IO.println s!"samples {s.length}, ok={ok}, firstBadPremise={prem}"
    IO.println s!"  scl rises {rises.length}, first {rises.take 3}, last {rises.drop (rises.length - 3)}"
    IO.println s!"  sda changes while scl high {changes}"
    IO.println s!"  sampled bits ({bits.length}) {bits}"
    IO.println s!"  SCL high runs {(runLens scl 1 s).take 5} .. {(runLens scl 1 s).drop ((runLens scl 1 s).length - 3)}"
    IO.println s!"  SCL low  runs {(runLens scl 0 s).take 3} .. {(runLens scl 0 s).drop ((runLens scl 0 s).length - 3)}"
    IO.println s!"  idle before/after {idleBefore (changes.getD 0 0) s} / {idleFrom (changes.getD 1 0) s}, \
      open-drain clean {odClean s}"
    IO.println s!"  HOSTOUT {(Expect.hostRead (preLength + hostOutOffset 0) 1 s)}, \
      HOSTSTAT {(Expect.hostRead (preLength + hostStatOffset 0) 1 s)}, \
      RX {(Expect.hostRead (preLength + rxOffset 0) 1 s)}"
