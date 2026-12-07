import Metronome.E2E.Scenario
import Metronome.E2E.Reactive

/-!
# The scenario kit: reusable stimulus pieces and output predicates

`Stim` builds the waveform lists of a `Scenario` (boot = reset pulse + SPI image load, host writes split into a
shared header and a per-parameter data part, peer waveforms on `uio_in`). `Expect` builds the Bool predicates
(`okL`) on the pin samples: pin selectors, level runs, asynchronous frames with a set of allowed timings, and synchronous
sampling at given cycles. Nothing here is trusted: a wrong predicate makes `Scenario.check` return `false`, and the
statement of an instance theorem shows the predicate it proves.

All functions walk the sample list once where they can (`Scenario.check` evaluates them under `native_decide` for
every parameter).
-/

namespace Metronome.E2E

open Metronome.Machine

namespace Stim

/-- Reset pulse, the SPI load of `img` at clk/16, then `gap` idle cycles. -/
def boot (img : Image) (gap : Nat := 8) : List PinIn := Spi.spiLoad img ++ Spi.idlePins gap

/-- The start of a host write to `addr` (lead, command `0x02`, two address bytes) with `CS_N` left low, so data bytes
follow in the same transaction. -/
def writeHead (addr : Nat) : List PinIn :=
  Spi.frameLead ++ (Spi.bytePins Spi.halfPeriod 0x02 ++ Spi.bytePins Spi.halfPeriod (addr / 256 % 256) ++
    Spi.bytePins Spi.halfPeriod (addr % 256))

/-- The data bytes of a host write and the end of the transaction. -/
def writeData (data : List Nat) : List PinIn :=
  data.flatMap (Spi.bytePins Spi.halfPeriod) ++ Spi.frameTail Spi.halfPeriod

/-- A whole host write (`writeHead addr ++ writeData data`; equal to `Spi.hostWrite addr data`). -/
def write (addr : Nat) (data : List Nat) : List PinIn := writeHead addr ++ writeData data

/-- `n` idle cycles of the host link. -/
def idle (n : Nat) : List PinIn := Spi.idlePins n

/-- The same pin sample with `uio_in` set to `v` (a peer device driving the bidirectional pins). -/
def withUio (p : PinIn) (v : Nat) : PinIn := { p with uio := BitVec.ofNat 8 v }

/-- A peer waveform on `uio_in` with the host link idle: one `uio_in` value per cycle. -/
def uio (vs : List Nat) : List PinIn := vs.map (withUio Spi.idlePin)

/-- A peer waveform on `ui_in`, reset released and `CS_N` (ui[1]) held high so the host link stays idle. -/
def ui (vs : List Nat) : List PinIn := vs.map (fun v => Spi.pin (v ||| 2))

/-- A host-link read of `n` bytes from `addr` (mode 0, clk/16): lead, command `0x03`, the 16-bit address, `n` dummy
bytes clocking the data out on `uo_out[0]`, tail. Decode it with `Expect.hostRead`. -/
def hostRead (addr n : Nat) : List PinIn :=
  Spi.frameLead ++
    (Spi.bytePins Spi.halfPeriod 0x03 ++ Spi.bytePins Spi.halfPeriod (addr / 256 % 256) ++
      Spi.bytePins Spi.halfPeriod (addr % 256) ++ (List.replicate n 0).flatMap (Spi.bytePins Spi.halfPeriod)) ++
  Spi.frameTail Spi.halfPeriod

/-- A symmetric clock on one `uio_in` bit with data on another, one bit per period, data changing while the clock is
low (SPI mode 0/1 controller, PS/2-style device clock, ...): `half` cycles low then `half` high per bit; `idleHigh`
inverts the clock. Values are `uio_in` words. -/
def clocked (clkBit dataBit half : Nat) (bits : List Nat) (idleHigh : Bool := false) : List Nat :=
  let ck (lvl : Nat) : Nat := if idleHigh then 1 - lvl else lvl
  bits.flatMap fun b =>
    List.replicate half ((ck 0 <<< clkBit) ||| (b <<< dataBit)) ++
      List.replicate half ((ck 1 <<< clkBit) ||| (b <<< dataBit))

/-- A UART frame on one input bit at a fixed number of cycles per bit (idle high): start, data LSB first, stop.
Values are bit levels; place them with `uio` / `ui` (e.g. `(Stim.uartBits 8 520 b).map (· <<< k)`). -/
def uartBits (n cyclesPerBit b : Nat) (stop : Nat := 1) : List Nat :=
  ((0 :: (List.range n).map (fun i => (b >>> i) &&& 1)) ++ List.replicate stop 1).flatMap
    (List.replicate cyclesPerBit)

end Stim

namespace Expect

/-! ## Pin selectors on a sample `(uo_out, uio_out, uio_oe)` -/

/-- Bit `i` of `uo_out` (`O8..O13` are `uo_out[2..7]`). -/
def out (i : Nat) (p : Pins) : Nat := (p.1 >>> i) &&& 1

/-- Bit `i` of `uio_out`. -/
def uioOut (i : Nat) (p : Pins) : Nat := (p.2.1 >>> i) &&& 1

/-- Bit `i` of `uio_oe`. -/
def uioOe (i : Nat) (p : Pins) : Nat := (p.2.2 >>> i) &&& 1

/-! ## Level runs -/

/-- `segs sel runs rest samples`: the selected pin holds each `(level, length)` run in turn, then `rest` to the end. -/
def segs (sel : Pins → Nat) : List (Nat × Nat) → Nat → List Pins → Bool
  | [], rest, ps => ps.all (fun p => sel p == rest)
  | (lvl, len) :: rs, rest, ps => (ps.take len).all (fun p => sel p == lvl) && segs sel rs rest (ps.drop len)

/-- The offset of the first sample (within `fuel`) whose selected pin differs from `lvl`. -/
def firstChange (sel : Pins → Nat) (lvl : Nat) : Nat → List Pins → Nat → Option Nat
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | k + 1, p :: ps, j => if sel p != lvl then some j else firstChange sel lvl k ps (j + 1)

/-- The length-`k` windows of a periodic timing pattern, one per rotation (e.g. the beat lengths of a fractional
baud generator). -/
def rotations (pat : List Nat) (k : Nat) : List (List Nat) :=
  (List.range pat.length).map fun r => (List.range k).map fun i => pat.getD ((r + i) % pat.length) 0

/-- **An asynchronous frame.** The selected pin holds `idleLvl` from cycle `settle` until it changes, within `wait`
cycles; from that cycle it carries `levels` with the run lengths of one of the allowed `timings`, the frame fits inside
the trace, and the pin then holds `idleLvl` to the end. -/
def asyncFrame (sel : Pins → Nat) (idleLvl settle wait : Nat) (levels : List Nat) (timings : List (List Nat))
    (samples : List Pins) : Bool :=
  match firstChange sel idleLvl wait (samples.drop settle) 0 with
  | none => false
  | some j =>
    let t0 := settle + j
    let rest := samples.drop t0
    timings.any fun ds =>
      decide (ds.length = levels.length) && decide (t0 + ds.sum ≤ samples.length) &&
        segs sel (levels.zip ds) idleLvl rest

/-- The levels of a UART frame, `n` data bits LSB first: start bit low, data, `stop` stop bits high. -/
def uartLevels (n b : Nat) (stop : Nat := 1) : List Nat :=
  0 :: (List.range n).map (fun i => (b >>> i) &&& 1) ++ List.replicate stop 1

/-- **Synchronous sampling.** The selected pin at each of the given cycles. -/
def sampleAt (sel : Pins → Nat) (cycles : List Nat) (samples : List Pins) : List Nat :=
  cycles.map fun c => sel (samples.getD c (0, 0, 0))

/-- The bits of `bs`, each byte MSB first. -/
def bitsMsb (bs : List Nat) : List Nat := bs.flatMap fun b => (List.range 8).map fun i => (b >>> (7 - i)) &&& 1

/-- The bits of `bs`, each byte LSB first. -/
def bitsLsb (bs : List Nat) : List Nat := bs.flatMap fun b => (List.range 8).map fun i => (b >>> i) &&& 1

/-- Pack bits into bytes, MSB first (a trailing partial byte is dropped). -/
def packMsb (bs : List Nat) : List Nat :=
  (List.range (bs.length / 8)).map fun j => ((bs.drop (8 * j)).take 8).foldl (fun acc b => acc * 2 + b) 0

/-- Pack bits into bytes, LSB first (a trailing partial byte is dropped). -/
def packLsb (bs : List Nat) : List Nat :=
  (List.range (bs.length / 8)).map fun j => ((bs.drop (8 * j)).take 8).foldr (fun b acc => acc * 2 + b) 0

/-- The bytes returned by a `Stim.hostRead _ n` that starts at absolute cycle `start`: `uo_out[0]` sampled at the
host link's SCK rising edges after the three header bytes, MSB first. -/
def hostRead (start n : Nat) (samples : List Pins) : List Nat :=
  packMsb ((sampleAt (out 0) ((List.range ((3 + n) * 8)).map fun j => start + 16 + 16 * j) samples).drop 24)

/-! ## Reference waveforms and receivers -/

/-- **Golden waveform.** The selected pin equals `ref n` at every cycle `n` in `[lo, hi)` (and the trace reaches `hi`). -/
def wave (sel : Pins → Nat) (ref : Nat → Nat) (lo hi : Nat) (samples : List Pins) : Bool :=
  let rec go (n : Nat) : List Pins → Bool
    | [] => decide (hi ≤ n)
    | p :: ps => if n < hi then (decide (n < lo) || sel p == ref n) && go (n + 1) ps else true
  go 0 samples

/-- The Manchester reference: before `cell0` the level `pre`; then cells of `2 * half` cycles, cell `c` carrying bit
`bits[c]` (`lead` extra leading cells of bit 0 first, `after` past the end) as the bit in the first half and its
complement in the second (`invert` swaps the halves, for the IEEE 802.3 vs G.E. Thomas conventions). -/
def manchester (cell0 half lead : Nat) (bits : List Nat) (pre : Nat := 0) (after : Nat := 0)
    (invert : Bool := false) (n : Nat) : Nat :=
  if n < cell0 then pre
  else
    let j := (n - cell0) / half
    let cell := j / 2
    let bit := if cell < lead then 0 else bits.getD (cell - lead) after
    let v := bit ^^^ (j % 2)
    if invert then 1 - v else v

/-- The cycles at which the selected pin changes from `from` to the other level (`from = 0`: rising edges). -/
def edges (sel : Pins → Nat) (fromLvl : Nat) (samples : List Pins) : List Nat :=
  let rec go (n : Nat) (prev : Nat) : List Pins → List Nat
    | [] => []
    | p :: ps => let v := sel p; (if prev == fromLvl && v != fromLvl then [n] else []) ++ go (n + 1) v ps
  match samples with
  | [] => []
  | p :: ps => go 1 (sel p) ps

/-- **A receiver for a chip-driven clock** (the chip is the controller: SPI controller, I2C, PS/2 host, ...): the
data pin at each edge of the clock pin (`fromLvl = 0`: rising edges), offset by `delay` cycles. -/
def sampleOnEdges (clk data : Pins → Nat) (fromLvl : Nat) (samples : List Pins) (delay : Nat := 0) : List Nat :=
  sampleAt data ((edges clk fromLvl samples).map (· + delay)) samples

/-- The selected pin's level on an open-drain line: `0` when the chip drives it low (`oe` set, `out` clear), `1`
otherwise (pulled up). -/
def openDrain (outSel oeSel : Pins → Nat) (p : Pins) : Nat := if oeSel p == 1 && outSel p == 0 then 0 else 1

end Expect

/-! ## Diagnostics (not part of any proof) -/

namespace Scenario

variable {α : Type} (sc : Scenario α)

/-- For each parameter: whether `okL` holds and the first cycle whose premise bit is false (if any). Use with
`#eval` or `lake env lean --run` to see why a `check` fails. -/
def diagnose (init : Machine.State := startState)
    (prem2 : Machine.State → PinIn → Machine.State → Bool := machPinPremisesB2) : List (Bool × Option Nat) :=
  let r0 := passL prem2 sc.pre init
  sc.params.map fun a =>
    let r := passL prem2 (sc.tail a) r0.2.2
    (sc.okL a (r0.1 ++ r.1), (r0.2.1 ++ r.2.1).findIdx? (· == false))

end Scenario

namespace Loop

variable {α σ : Type} (L : Loop α σ)

/-- For each parameter: whether `okL` holds, the first failing premise cycle, and the pin samples (for printing). -/
def diagnose (init : Machine.State := startState)
    (prem2 : Machine.State → PinIn → Machine.State → Bool := machPinPremisesB2) :
    List (Bool × Option Nat × List Pins) :=
  let r0 := passL prem2 L.pre init
  L.params.map fun a =>
    let r := loopRun prem2 (L.peer a) (L.N - L.pre.length) (L.peer a).init r0.2.2
    (L.okL a (r0.1 ++ r.1), (r0.2.1 ++ r.2.1).findIdx? (· == false), r0.1 ++ r.1)

end Loop

namespace Peer

/-- The level of an open-drain bus (`bus` = mask of the bus bits on `uio`): pulled up, low where the chip drives low
(`uio_oe` set with `uio_out` clear) or the peer pulls low (`low` mask). Shared by peers and predicates. -/
def busLine (bus : Nat) (o : Pins) (low : Nat) : Nat :=
  let chipLow := o.2.2 &&& (bus ^^^ (bus &&& o.2.1))
  bus ^^^ (bus &&& (chipLow ||| low))

/-- An open-drain bus with a responder whose pull-low mask acts **in the same cycle** it sees the chip's outputs
(a combinational responder). Most real devices react a cycle later: use `openDrainReg` for those (a same-cycle
release at a clock edge can race the controller's sampling, as the I2C instance found). `ui` holds the idle host
link. -/
def openDrain {σ : Type} (init : σ) (bus : Nat) (resp : σ → Pins → Nat × σ) : Peer σ where
  init := init
  step q o :=
    let r := resp q o
    (Stim.withUio Spi.idlePin (busLine bus o r.1), r.2)

/-- An open-drain bus with a **registered** responder: the pull-low mask it computes from this cycle's outputs is
applied from the next cycle on (state = applied mask × responder state). -/
def openDrainReg {σ : Type} (init : σ) (bus : Nat) (resp : σ → Pins → Nat × σ) : Peer (Nat × σ) where
  init := (0, init)
  step x o :=
    let r := resp x.2 o
    (Stim.withUio Spi.idlePin (busLine bus o x.1), (r.1, r.2))

end Peer


end Metronome.E2E
