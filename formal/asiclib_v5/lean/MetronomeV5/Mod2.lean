import MetronomeV5.Tmmask

/-! A direct TX stream feeds LINE0. The same byte and MOD2 value are loaded
in both cases. Only the selector changes. No core is programmed or started. -/

set_option autoImplicit false

namespace MetronomeV5.Phase3B

open Gen.TtUmBrentiusMetronome MetronomeV5.Tmmask

/-- SPI writes at clk/8. The readback path uses `Tmmask.readFrames` at clk/16. -/
def writeFast (addr : Nat) (data : List Nat) : List Nat :=
  spiFrames ([0x02, addr / 256 % 256, addr % 256] ++ data) 4

def txData : Nat := 0x1100
def rxData : Nat := 0x1400
def a0Lut : List Nat := List.replicate 4 0xAA

def streamFrames (index mode base length : Nat) : List Nat :=
  writeFast (0x20D0 + 8 * index) ([mode] ++ le16 base ++ le16 length ++ [0, 0]) ++
  writeFast (0x2452 + 4 * index) [1] -- rewind

def txSetup (bytes : List Nat) : List Input :=
  resetWave ++ segWave (0, writeFast txData bytes ++ streamFrames 0 0 0x100 bytes.length ++
    writeFast 0x2180 ([0x04, 0x24, 0, 0] ++ a0Lut)) -- OUT8: LINE0.COMMITTED[0] -> uo_out[2]

/-- The LINE register block with disabled taps 1/2 and no edge following. -/
def lineCfg (modulus tap0 edge pins snap : Nat) (lut0 : List Nat) (mod2 v5 : Nat) : List Nat :=
  le16 1 ++ le16 modulus ++ le16 tap0 ++ le16 0xFFFF ++ le16 0xFFFF ++
  le16 0 ++ le16 0 ++ le16 0xFFFF ++ [edge, 0, pins, snap] ++ lut0 ++
  List.replicate 5 0 ++ le16 mod2 ++ [v5]

def txLevel (o : Output) : Bool := o.uo_out.getLsbD 2

end MetronomeV5.Phase3B

namespace MetronomeV5.Mod2

open Gen.TtUmBrentiusMetronome ASIClib MetronomeV5.Tmmask MetronomeV5.Phase3B

def pre : List Input := txSetup [0x55]

def armFrames (selected : Bool) : List Nat :=
  writeFast LINE0 (Phase3B.lineCfg 8 0xFFFF 0x10 0 3 (List.replicate 4 0) 13
    (if selected then 0x05 else 0x04)) ++
  writeFast LRT0_CTL [2] ++ List.replicate 40 IDLE

def window : Nat := 100

def startCycle : Nat := pre.length + (armFrames false).length

def body (selected : Bool) : List Input :=
  segWave (0, armFrames selected) ++ List.replicate window (pin 1 1 IDLE)

def pinWave (tr : List Output) : List Bool := ((tr.drop startCycle).take window).map txLevel

/-- The 0x55 stream is LSB first. Each complete high cell lasts MOD2 cycles
when selected. Each low cell lasts MOD cycles, including in the control. -/
def expectedWave (selected : Bool) : List Bool :=
  let high := if selected then 13 else 8
  let cells := (List.replicate 4 (List.replicate high true ++ List.replicate 8 false)).flatten
  List.replicate 4 false ++ cells ++ List.replicate (window - 4 - cells.length) false

def scenario : Scenario Bool Input Output where
  params := [false, true]
  pre := pre
  body := body
  idle := pin 1 1 IDLE
  N := startCycle + window
  okL selected tr := pinWave tr == expectedWave selected && tr.all (fun o => o.uio_oe == 0#8)

end MetronomeV5.Mod2
