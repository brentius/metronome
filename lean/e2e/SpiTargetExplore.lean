import Metronome.E2E.Fast
import Metronome.E2E.Kit
import Metronome.E2E.Images.SpiTarget

/-!
# Exploration for the SPI-target scenario

Run: `lake env lean --run e2e/SpiTargetExplore.lean`

Prints the O8 samples at each controller SCK falling edge (the controller samples MISO there) for several
half-periods, plus the premise bits around the transfer and the total prefix length.
-/

open Metronome.E2E Metronome.Machine

namespace SpiTargetExplore

/-- Bits of `bs`, MSB first (local copy; `Expect.bitsMsb` is inside `namespace Expect`). -/
def bitsMsb (bs : List Nat) : List Nat :=
  bs.flatMap fun b => (List.range 8).map fun i => (b >>> (7 - i)) &&& 1

/-- `n` copies of `v`. -/
def rep (n v : Nat) : List Nat := List.replicate n v

/-- A mode-1 peer waveform on `uio_in`: SCK on bit 0, MOSI on bit 1.
One `h`-cycle low half carrying MOSI bit 0, then for each bit `h` cycles high and `h` cycles low, MOSI held. -/
def peer (h : Nat) (mosi : List Nat) : List Nat :=
  let bs := bitsMsb mosi
  let first := match bs with | b :: _ => b | [] => 0
  rep h (first <<< 1) ++
    bs.flatMap fun b => rep h (1 ||| (b <<< 1)) ++ rep h (b <<< 1)

/-- Cycle offsets of the SCK falling edges within the peer waveform. -/
def fallOffsets (h : Nat) (nbits : Nat) : List Nat :=
  (List.range nbits).map fun i => h + i * 2 * h + h

/-- Shared prefix: boot, the doorbell write (0x01 to 0x2403), then a few idle cycles. -/
def pre : List PinIn := Stim.boot SpiTargetImage.writes ++ Stim.write 0x2403 [0x01] ++ Stim.idle 12

/-- The peer body for half-period `h` and MOSI bytes `mosi`. -/
def body (h : Nat) (mosi : List Nat) : List PinIn := Stim.uio (peer h mosi)

/-- O8 of the sample. -/
def o8 (p : Pins) : Nat := Expect.out 2 p

/-- A host-link read of four bytes at `addr`, mode 0, clk/16. -/
def readFrame (addr : Nat) : List PinIn :=
  Spi.frameLead ++
    (Spi.bytePins Spi.halfPeriod 0x03 ++ Spi.bytePins Spi.halfPeriod (addr / 256 % 256) ++
      Spi.bytePins Spi.halfPeriod (addr % 256) ++ Spi.bytePins Spi.halfPeriod 0 ++
      Spi.bytePins Spi.halfPeriod 0 ++ Spi.bytePins Spi.halfPeriod 0 ++
      Spi.bytePins Spi.halfPeriod 0) ++
    Spi.frameTail Spi.halfPeriod

/-- The 56 host-link SCK rising-edge offsets in `readFrame` (7 bytes, 8 bits each). -/
def readRises : List Nat :=
  (List.range 7).flatMap fun k => (List.range 8).map fun i => 8 + k * 128 + i * 16 + 8

/-- Pack bits MSB first into bytes. -/
def packBits (bs : List Nat) : List Nat :=
  (List.range (bs.length / 8)).map fun j =>
    (bs.drop (8 * j)).take 8 |>.foldl (fun acc b => acc * 2 + b) 0

/-- Print, per half-period, the 32 sampled MISO bits and whether all premises passed. -/
def main : IO Unit := do
  let r0 := passL machPinPremisesB2 pre startState
  IO.println s!"pre length = {pre.length}"
  IO.println s!"prefix premises all = {r0.2.1.all id}"
  IO.println s!"prefix false premise cycles = {(List.range r0.2.1.length).filter (fun i => !(r0.2.1.getD i true))}"
  for h in [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 20, 21, 24, 32, 40, 41, 48, 64, 100] do
    let b := body h [0x5A, 0xC3, 0x00, 0xFF]
    let r := passL machPinPremisesB2 b r0.2.2
    let falls := fallOffsets h 32
    let got := falls.map fun c => o8 (r.1.getD c (0, 0, 0))
    let wrong := (got.zip (bitsMsb [0xA5, 0x3C, 0xE1, 0x07])).filter (fun (a, b) => a != b)
    IO.println s!"h={h}: bodyLen={b.length} sample={got} wrongBits={wrong.length} premises={r.2.1.all id}"
    if !r.2.1.all id then
      IO.println s!"  false premise at tail cycles: {(List.range r.2.1.length).filter (fun i => !(r.2.1.getD i true))}"
  for addr in [0x1010, 0x1100] do
    for h in [12] do
      let mosi := [0x5A, 0xC3, 0x00, 0xFF]
      let b := body h mosi ++ Stim.idle 16 ++ readFrame addr
      let r := passL machPinPremisesB2 b r0.2.2
      let frameStart := b.length - (readFrame addr).length
      for d in [-16, -12, -10, -8, -6, -4, -2, 0, 2, 4] do
        let bits := readRises.map fun c =>
          Expect.out 0 (r.1.getD (Int.toNat (Int.ofNat frameStart + Int.ofNat c + d)) (0, 0, 0))
        IO.println s!"read {addr} off {d}: {packBits (bits.drop 24)}"
      IO.println s!"  premises={r.2.1.all id}"

end SpiTargetExplore

def main : IO Unit := SpiTargetExplore.main
