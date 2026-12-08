import MetronomeV5.Model
import ASIClib.Scenario

/-!
# Metronome v5 TMMASK, end to end on the RTL-generated model (data only)

The scenario of `code/tests/lockstep_v2/test_v5_features.py::tmmask` (D1), stated
over the ASIClib model generated from the committed v5 RTL (`Model.lean`, from
`src/` at `8b6f491`), with nothing between the theorem and the pins.

Everything reaches the chip through its pins, per cycle:

* reset: `rst_n` low for 3 cycles, then 6 idle cycles;
* SPI host link (wiki/SPEC_V2.md section 9; SCK `ui_in[0]`, CS_N `ui_in[1]`,
  MOSI `ui_in[2]`, MISO `uo_out[0]`; mode 0, MSB first, SCK = clk/16): write
  the 32-byte LINE 0 block (`MOD = 100`, tap 0 at phase 50, `EDGE` = follower
  on a P0 rise, and `T0EDGE[7]` = **TMMASK**, the v5 bit under test), then
  `LRT0.CTL = ARM | REN`;
* P0 (`uio_in[0]`) rises (the line starts), falls after 10 cycles and rises
  again 4 cycles later: a follower edge accepted before tap 0 is reached,
  which v4 always flags as `TAPMISS`;
* SPI reads of `LRT0.STAT`, the 9 CTRL registers (`ID` at 7, `ERRSUM` at 8),
  a write-1-to-clear of `LRT0.STAT.TAPMISS`, and a final `LRT0.STAT` read.

The spec (`spec`), per value of TMMASK, on the bytes decoded from MISO:

* `LRT0.STAT` reads `0x01` (TAPMISS) with TMMASK = 0 and `0x00` with TMMASK = 1;
* `ERRSUM` bit 2 (any TAPMISS) equals that TAPMISS bit;
* `CTRL.ID` reads `0xA2` (`0xA0 | MD_VERSION`);
* after the W1C, `LRT0.STAT` reads `0x00`;
* `uio_oe` is 0 on every cycle, so the open-loop `uio_in` waveform is exactly
  what the physical pads see (the harness's pad model is
  `uio_in = uio_out & uio_oe | ext & ~uio_oe`).

The MISO decoder mirrors `sim/reference/metronome2/spi.py::decode_read`: on each
rising SCK frame `i` of a read transaction it samples `uo_out[0]` during cycle
`i - 1`, drops the 24 command/address bits and packs the rest MSB first.
-/

set_option autoImplicit false

namespace MetronomeV5.Tmmask

open Gen.TtUmBrentiusMetronome
open ASIClib

/-! ## Pins and SPI frames -/

/-- `ui_in` bits of the host link. -/
def SCK : Nat := 1
def CSN : Nat := 2
def MOSI : Nat := 4
/-- CS_N high, SCK low, MOSI low. -/
def IDLE : Nat := CSN

/-- One cycle at the pins: `ui_in`, `uio_in`, `rst_n` (`ena` is 1, as on Tiny Tapeout). -/
def pin (rst uio ui : Nat) : Input :=
  { ui_in := BitVec.ofNat 8 ui, uio_in := BitVec.ofNat 8 uio, ena := 1#1, rst_n := BitVec.ofNat 1 rst }

/-- An SPI transaction as `ui_in` frames (`spi.py::_bytes_frames`, SCK half period 8). -/
def spiFrames (bs : List Nat) (half : Nat := 8) : List Nat :=
  List.replicate 4 IDLE ++ List.replicate 4 0 ++
  bs.flatMap (fun b => [7, 6, 5, 4, 3, 2, 1, 0].flatMap fun i =>
    let mosi := if b.testBit i then MOSI else 0
    List.replicate half mosi ++ List.replicate half (mosi ||| SCK)) ++
  List.replicate half 0 ++ List.replicate 4 IDLE

/-- Host write: command `0x02`, address, data. -/
def writeFrames (addr : Nat) (data : List Nat) : List Nat :=
  spiFrames ([0x02, addr / 256 % 256, addr % 256] ++ data)

/-- Host read of `n` bytes: command `0x03`, address, `n` dummy bytes. -/
def readFrames (addr n : Nat) : List Nat :=
  spiFrames ([0x03, addr / 256 % 256, addr % 256] ++ List.replicate n 0)

/-! ## The configuration -/

/-- Host addresses (`src/md2_map.vh`; `metronome2_tools/v5_tables.py`). -/
def LINE0 : Nat := 0x2000
def LRT0_CTL : Nat := 0x2412
def LRT0_STAT : Nat := 0x2415
def CTRL : Nat := 0x2400

def le16 (v : Nat) : List Nat := [v % 256, v / 256 % 256]

/-- The 32-byte LINE 0 block (`v5_tables.line_cfg`): `INC = 1`, `MOD = 100`,
`T0 = 50`, `T1 = T2 = 0xFFFF` (off), `PRE = 0`, window `0..0xFFFF`,
`EDGE = 0x90` (pin P0, rise, follower), `T0EDGE = TMMASK << 7`, `PINS = 0`,
`SNAP = 3`, both LUTs 0, `HOLD = 0`, `MOD2 = 0`, `V5 = 0`. -/
def lineCfg (tmmask : Bool) : List Nat :=
  le16 1 ++ le16 100 ++ le16 50 ++ le16 0xFFFF ++ le16 0xFFFF ++ le16 0 ++ le16 0 ++ le16 0xFFFF ++
  [0x90, if tmmask then 0x80 else 0x00, 0x00, 0x03] ++ List.replicate 4 0 ++ List.replicate 4 0 ++
  [0, 0, 0, 0]

/-! ## The waveform -/

/-- A segment: the P0 level (`uio_in`) held during it, and its `ui_in` frames. -/
abbrev Seg := Nat × List Nat

/-- Everything after reset, in order. Reads are segments 6, 7 and 9. -/
def segs (tmmask : Bool) : List Seg :=
  [ (0, writeFrames LINE0 (lineCfg tmmask)),
    (0, writeFrames LRT0_CTL [0x06]),          -- ARM | REN
    (0, List.replicate 40 IDLE),              -- settle
    (1, List.replicate 10 IDLE),              -- P0 rises: the line starts
    (0, List.replicate 4 IDLE),               -- P0 low
    (1, List.replicate 20 IDLE),              -- P0 rises again before tap 0: early follower edge
    (1, readFrames LRT0_STAT 1),
    (1, readFrames CTRL 9),
    (1, writeFrames LRT0_STAT [0x01]),        -- W1C TAPMISS
    (1, readFrames LRT0_STAT 1) ]

/-- Reset: `rst_n` low for 3 cycles, then 6 idle cycles. -/
def resetWave : List Input := List.replicate 3 (pin 0 0 IDLE) ++ List.replicate 6 (pin 1 0 IDLE)

def segWave (s : Seg) : List Input := s.2.map (pin 1 s.1)

def body (tmmask : Bool) : List Input := (segs tmmask).flatMap segWave

/-- First cycle of segment `k` (the segment lengths do not depend on TMMASK). -/
def segStart (k : Nat) : Nat :=
  resetWave.length + (((segs false).take k).map (fun s => s.2.length)).sum

/-! ## Observing MISO -/

/-- MISO (`uo_out[0]`) of an output sample. -/
def miso (o : Output) : Bool := o.uo_out.getLsbD 0

def bitsToBytes : List Bool → List Nat
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      ([b0, b1, b2, b3, b4, b5, b6, b7].foldl (fun acc b => 2 * acc + if b then 1 else 0) 0) ::
        bitsToBytes rest
  | _ => []

/-- The `n` data bytes of a read transaction with frames `fs` starting at cycle
`start` (`spi.py::decode_read`). -/
def decodeRead (tr : Array Output) (start : Nat) (fs : List Nat) (n : Nat) : List Nat :=
  let idx := List.range fs.length
  let rises := idx.filter fun i =>
    (fs.getD i 0) &&& SCK != 0 && (i == 0 || (fs.getD (i - 1) 0) &&& SCK == 0)
  let bits := rises.map fun i => if i < 2 then false else ((tr[start + i - 1]?).map miso).getD false
  bitsToBytes ((bits.drop 24).take (8 * n))

/-- What the checker reads off the pins. -/
structure Obs where
  statBefore : List Nat
  ctrl : List Nat
  statAfter : List Nat
  oeQuiet : Bool
  deriving Repr

def observe (tr : List Output) : Obs :=
  let a := tr.toArray
  { statBefore := decodeRead a (segStart 6) (readFrames LRT0_STAT 1) 1
    ctrl := decodeRead a (segStart 7) (readFrames CTRL 9) 9
    statAfter := decodeRead a (segStart 9) (readFrames LRT0_STAT 1) 1
    oeQuiet := tr.all fun o => o.uio_oe == 0#8 }

/-! ## The spec and the scenario -/

/-- TAPMISS (`LRT.STAT` bit 0) as the v5 spec says: set by the early edge unless masked. -/
def tapmissWant (tmmask : Bool) : Nat := if tmmask then 0 else 1

def spec (tmmask : Bool) (o : Obs) : Bool :=
  o.statBefore == [tapmissWant tmmask] &&
  o.ctrl.length == 9 &&
  o.ctrl.getD 7 0 == 0xA2 &&
  (o.ctrl.getD 8 0 / 4) % 2 == tapmissWant tmmask &&
  o.statAfter == [0] &&
  o.oeQuiet

/-- The horizon: the whole waveform (8,267 cycles; the same for both values). -/
def N : Nat := resetWave.length + (body false).length

def scenario : Scenario Bool Input Output where
  params := [false, true]
  pre := resetWave
  body := body
  idle := pin 1 1 IDLE
  N := N
  okL tmmask tr := tr.length == N && spec tmmask (observe tr)

end MetronomeV5.Tmmask
