import Metronome.E2E.UartTx

/-!
# Planted faults (test, not build): the predicate must reject a wrong image or a wrong expectation

Runs the machine once for the real image and byte 0xA5, then:

* expects a *different* byte on the same trace (the eight data bits differ) — must be `false`;
* loads a corrupted image with `L0.INC = 7` (the beat is 447/446 cycles instead of 521/520, so every bit length is
  wrong) — the same byte must be `false`;
* one more: `L0.MOD = 3124` (a one-off in the beat modulus).

Run from `lean/`: `lake env lean --run e2e/PlantedFault.lean` (interpreter, ~2 min). The stimulus of each image is
built once outside the cycle loop (a per-call rebuild would be quadratic).
-/

open Metronome.E2E Metronome.E2E.UartTx Metronome.Machine

/-- Replace the two bytes of `L0.INC` (0x2000) in the image. -/
def withInc (v : Nat) : Image :=
  UartTxImage.writes.map fun (a, d) => if a = 0x2000 then (a, [v % 256, v / 256]) else (a, d)

/-- Replace the two bytes of `L0.MOD` (0x2002) in the image. -/
def withMod (v : Nat) : Image :=
  UartTxImage.writes.map fun (a, d) => if a = 0x2002 then (a, [v % 256, v / 256]) else (a, d)

def main : IO Unit := do
  let bA5 : Fin 256 := ⟨0xA5, by decide⟩
  let r := pass machPinPremisesB (stim bA5) horizon 0 start
  IO.println s!"real image, byte 0xA5: okL' = {okL' 0xA5 r.1}, premises = {r.2.all id}"
  IO.println s!"expected 0xA6 on the 0xA5 trace: {okL' 0xA6 r.1} (must be false)"
  IO.println s!"expected 0x5A on the 0xA5 trace: {okL' 0x5A r.1} (must be false)"
  IO.println s!"expected 0x00 on the 0xA5 trace: {okL' 0x00 r.1} (must be false)"

  -- corrupted image 1: L0.INC = 7
  let pre7 := (Spi.spiLoad (withInc 7) ++ Spi.idlePins idleWait ++ Spi.frameLead ++
      (Spi.bytePins Spi.halfPeriod 0x02 ++ Spi.bytePins Spi.halfPeriod 0x24 ++
        Spi.bytePins Spi.halfPeriod 0x04)).toArray
  let plen7 := pre7.size
  let stim7 : Nat → PinIn := fun n =>
    if n < plen7 then pre7.getD n Spi.idlePin
    else if n < plen7 + dataLen then Spi.bytePinAt Spi.halfPeriod 0xA5 (n - plen7)
    else if n < plen7 + dataLen + tailLen then
      (Spi.frameTail Spi.halfPeriod).getD (n - plen7 - dataLen) Spi.idlePin
    else Spi.idlePin
  IO.println s!"corrupted image prelude length {plen7} = real {preludeLen}"
  let r7 := pass (fun _ _ => true) stim7 horizon 0 start
  IO.println s!"image with L0.INC = 7, byte 0xA5: okL' = {okL' 0xA5 r7.1} (must be false)"

  -- corrupted image 2: L0.MOD = 3124
  let preM := (Spi.spiLoad (withMod 3124) ++ Spi.idlePins idleWait ++ Spi.frameLead ++
      (Spi.bytePins Spi.halfPeriod 0x02 ++ Spi.bytePins Spi.halfPeriod 0x24 ++
        Spi.bytePins Spi.halfPeriod 0x04)).toArray
  let plenM := preM.size
  let stimM : Nat → PinIn := fun n =>
    if n < plenM then preM.getD n Spi.idlePin
    else if n < plenM + dataLen then Spi.bytePinAt Spi.halfPeriod 0xA5 (n - plenM)
    else if n < plenM + dataLen + tailLen then
      (Spi.frameTail Spi.halfPeriod).getD (n - plenM - dataLen) Spi.idlePin
    else Spi.idlePin
  let rM := pass (fun _ _ => true) stimM horizon 0 start
  IO.println s!"image with L0.MOD = 3124, byte 0xA5: okL' = {okL' 0xA5 rM.1} (must be false)"
