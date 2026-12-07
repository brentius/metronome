import Metronome.E2E.Protocols.UartTx
/-! Closed-loop framework sanity checks (`lake env lean --run e2e/LoopCheck.lean`).
1. UART TX as a `Loop` whose peer replays the scenario body (`Peer.replay`): the closed-loop checker must agree with the
   open-loop one (true on the real predicate, false on a wrong byte).
2. A genuinely reactive peer: it replays the body, but after the write it watches O8 and, once the start bit has
   appeared, pulls reset low. The UART predicate must then fail (the frame is cut short) — the peer's reaction reaches
   the chip.
3. Kit decoders on the real UART trace: `Expect.edges` finds the start bit's falling edge where `asyncFrame` does. -/
open Metronome.E2E Metronome.E2E.Protocols.UartTx Metronome.Machine

def sampleBytes : List (Fin 256) := [0x00, 0xA5, 0x5A]

def replayLoop (wrong : Bool) : Loop (Fin 256) (List PinIn) where
  params := sampleBytes
  pre := scenario.pre
  peer b := Peer.replay (scenario.body b)
  N := scenario.N
  okL b s := scenario.okL (if wrong then b + 1 else b) s

/-- Peer state: cycles since the prefix (`< 2^20`) plus a flag (`2^20`) once O8 went low. -/
def resetLoop : Loop (Fin 256) Nat where
  params := sampleBytes
  pre := scenario.pre
  peer b :=
    { init := 0
      step := fun q o =>
        let n := q % 1048576
        let seen := q ≥ 1048576 || (n ≥ 140 && Expect.out 2 o == 0)
        let p := (scenario.body b).getD n Spi.idlePin
        ((if seen then { p with rstn := false } else p), (n + 1) + (if seen then 1048576 else 0)) }
  N := scenario.N
  okL b s := scenario.okL b s

def main : IO Unit := do
  IO.println s!"replay loop, real predicate: {(replayLoop false).check startState machPinPremisesB2} (expect true)"
  IO.println s!"replay loop, wrong byte:     {(replayLoop true).check startState machPinPremisesB2} (expect false)"
  IO.println s!"reset-on-start peer:         {resetLoop.diagnose.map (·.1)} (expect all false)"
  let d := (replayLoop false).diagnose
  for (ok, prem, s) in d do
    let falls := (Expect.edges (Expect.out 2) 1 s).filter (· ≥ 14916)
    IO.println s!"  ok={ok} firstBadPremise={prem} firstFallAfterSettle={falls.head?}"
