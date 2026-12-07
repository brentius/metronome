import Metronome.E2E.Load
import Metronome.E2E.Images.UartTx

/-! Dump the load waveform of the UART image (plus one `CTRL.HOSTIN` write of 0xA5) for the Python cross-check in
`lean/e2e/check_load.py`. One line per cycle: `ui uio rst_n`; a first line `#len N`. Not part of the library build
(run with `lake env lean --run lean/e2e/DumpWave.lean` from `lean/`). -/

open Metronome.E2E

def enc (p : Metronome.Machine.PinIn) : String :=
  s!"{p.ui.toNat} {p.uio.toNat} {if p.rstn then 1 else 0}"

def main : IO Unit := do
  let wave := Spi.spiLoad UartTxImage.writes ++ Spi.hostWrite 0x2404 [0xA5]
  IO.println s!"#len {wave.length}"
  for p in wave do
    IO.println (enc p)
