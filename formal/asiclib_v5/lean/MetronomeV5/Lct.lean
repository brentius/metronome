import MetronomeV5.Mod2

/-! LCT0 emits a short USB-style NRZI sequence. A wire peer connects dedicated
OUT8 to P1, where LCT1 decodes into stream 1. The illegal transmitter omits the
stuffed transition. Both configurations load all 16 entries of both tables. -/

set_option autoImplicit false

namespace MetronomeV5.Lct

open Gen.TtUmBrentiusMetronome ASIClib MetronomeV5.Tmmask MetronomeV5.Phase3B

/-- Entries indexed by `{state[2:0], d}`. States 0–5 count ones, state 6
emits a stuffed transition with hold. The illegal encoder has no hold entry. -/
def txTable (stuffed : Bool) : List Nat :=
  (List.range 8).flatMap fun s =>
    if !stuffed then [0x48, 0x40]
    else if s < 6 then [0x48, 0x40 + (s + 1)]
    else [0x68, 0x68]

/-- RX difference mode: a seventh unchanged level flags LCTERR and drops
the bit. A timely stuffed transition is also dropped, with no fault. -/
def rxTable : List Nat :=
  (List.range 8).flatMap fun s => if s < 6 then [0, 0x08 + (s + 1)] else [0x20, 0xA0]

def pre : List Input :=
  txSetup [0xFE, 0] ++ segWave (0, streamFrames 1 1 0x400 1)

def armFrames (stuffed : Bool) : List Nat :=
  writeFast 0x20E0 (txTable stuffed) ++ writeFast 0x20F0 rxTable ++
  writeFast LINE0 (Phase3B.lineCfg 16 0xFFFF 0x10 0 3 (List.replicate 4 0) 0 0x24) ++
  writeFast 0x2020 (Phase3B.lineCfg 16 8 0x11 1 0 a0Lut 0 0xF8) ++
  writeFast LRT0_CTL [2] ++ writeFast 0x241A [2] ++ List.replicate 40 IDLE

def window : Nat := 300
def startCycle : Nat := pre.length + (armFrames true).length
def lrt1Stat : Nat := 0x241D
def readRx : List Nat := readFrames rxData 1
def readStat : List Nat := readFrames lrt1Stat 1
def clearTapmiss : List Nat := writeFast lrt1Stat [1]
def clearLcterr : List Nat := writeFast lrt1Stat [2]

def body (stuffed : Bool) : List Input :=
  segWave (0, armFrames stuffed) ++
  segWave (1, List.replicate window IDLE ++ readRx ++ readStat ++ clearTapmiss ++ readStat ++
    clearLcterr ++ readStat)

/-- Dedicated OUT8 is wired to input P1. P0 is the external start line.
Resolve bidirectional pads using output-enable on each cycle. -/
def wire (i : Input) (o : Output) : Input :=
  let ext := i.uio_in ||| (if txLevel o then 2#8 else 0#8)
  { i with uio_in := (o.uio_out &&& o.uio_oe) ||| (ext &&& ~~~o.uio_oe) }

def idle : Input := pin 1 1 IDLE

def peer (stuffed : Bool) : Peer (List Input) Input Output where
  init := body stuffed
  step
    | p :: ps, o => (wire p o, ps)
    | [], o => (wire idle o, [])

/-- Pin levels for LSB-first 0xFE, 0x00. The good sequence holds high for
the initial zero and six ones, then changes level for the inserted zero. -/
def expectedWire (stuffed : Bool) : List Bool :=
  let levels := if stuffed then
      List.replicate 7 true ++ [false, false] ++ (List.replicate 4 [true, false]).flatten
    else List.replicate 8 true ++ (List.replicate 4 [false, true]).flatten
  let cells := levels.flatMap (List.replicate 16)
  List.replicate 4 false ++ cells ++ List.replicate (window - 4 - cells.length) false

def expectedRx (stuffed : Bool) : List Nat := if stuffed then [0xFE] else [0x7E]
def expectedStat (stuffed : Bool) : List Nat := if stuffed then [0] else [2]

structure Obs where
  txWave : List Bool
  rx : List Nat
  statBefore : List Nat
  statAfterTapmissW1c : List Nat
  statAfterLcterrW1c : List Nat
  oeQuiet : Bool

def observe (tr : List Output) : Obs :=
  let pins := tr.toArray
  let rxStart := startCycle + window
  let before := rxStart + readRx.length
  let afterTapmiss := before + readStat.length + clearTapmiss.length
  let afterLcterr := afterTapmiss + readStat.length + clearLcterr.length
  { txWave := ((tr.drop startCycle).take window).map txLevel
    rx := decodeRead pins rxStart readRx 1
    statBefore := decodeRead pins before readStat 1
    statAfterTapmissW1c := decodeRead pins afterTapmiss readStat 1
    statAfterLcterrW1c := decodeRead pins afterLcterr readStat 1
    oeQuiet := tr.all fun o => o.uio_oe == 0#8 }

def spec (stuffed : Bool) (o : Obs) : Bool :=
  o.txWave == expectedWire stuffed && o.rx == expectedRx stuffed &&
  o.statBefore == expectedStat stuffed && o.statAfterTapmissW1c == expectedStat stuffed &&
  o.statAfterLcterrW1c == [0] && o.oeQuiet

def scenario : Loop Bool (List Input) Input Output where
  params := [false, true]
  pre := pre
  peer := peer
  idle := idle
  N := pre.length + (body true).length
  okL stuffed tr := spec stuffed (observe tr)

end MetronomeV5.Lct
