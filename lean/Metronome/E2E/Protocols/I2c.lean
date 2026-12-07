import Metronome.E2E.Kit
import Metronome.E2E.Images.I2c

/-!
# I2C controller and a reactive target on an open-drain bus

Program: `code/host2/examples/i2c_controller.mas`, compiled by Score `scorec` from `code/score/lib/i2c.score`
(role controller) and copied unmodified from `data/raw/score_speed_20261115T2045/rtl_matrix_c/i2c_controller_100000.mas`
(source SHA-256 in `I2cImage.sourceSha256`; image `I2cImage.writes`). It is the 100 kHz configuration: line 0 is a
`inc 1 / mod 600` beat generator (600 cycles = 0.1 MHz at 60 MHz) with taps at 150/300/450 cycles; `O0` is SCL,
`O1` is SDA, both open-drain (`uio_out = 0` with `uio_oe = 1` pulls low, released otherwise); the chip samples SDA on
`P1` (`uio_in[1]`) at the high-phase hold tap (300 cycles into the beat); the line holds SCL high there too, so a
target may stretch it (this target does not).

## Driving the program from the host

* Stream 0 (`S0`, tx, MSB first) holds the transaction bits of one request. The layout is
  `addr(7) rw(1)` then, for a write, `(1, data(8))* 0`, then `0` for stop (`1` would be a repeated START); see
  `metronome2_tools/bus.controller_tx` and `i2c_controller_100000.metadata.json`.
* The host writes the stream bytes to data RAM 0x1000, sets `S0.LEN` (0x20D3, bytes), rewinds `S0` (0x2452) and
  writes any byte to `CTRL.HOSTIN` (0x2404) to start one transaction.
* The controller reports at the end: `HOSTOUT` (0x2405) = 0 completed / 1 address not acknowledged, `HOSTSTAT`
  (0x2406) bit 1 = `OUTV` (report valid). The RX stream (stream 1, data RAM 0x400) records `ack_addr, ack_data` (the
  levels the controller sampled on the two acknowledge clocks) and is flushed at the STOP.

`body b` is exactly that sequence for one write request to address `0x42` carrying the parameter byte `b`, followed
by three host reads: `HOSTOUT`, `HOSTSTAT` and the first byte of the RX stream at data RAM 0x400. The peer below
replays `body` (the host link is `ui`) and runs the target on the bus (`uio_in`) at the same time.

## The target (`tgtNext`)

The target watches the **bus level** it computes itself (the wired AND of the chip's open-drain drive and its own
pull-low mask, `busLine`), exactly like `Peer.openDrain`:

* START/STOP: SDA changes while SCL is high (fall = START, rise = STOP), as in UM10204 §3.1.4;
* on every SCL rising edge it shifts one address/data bit (MSB first);
* on the SCL falling edge after the 8th bit of a byte it asserts SDA low for the acknowledge clock, and releases it
  after the 9th; the target ACKs its own address, answers other addresses with no drive, and (config `nack`) can
  never acknowledge at all;
* in read mode it drives the bits of `cfg.rd` from the low phase before each rising edge and releases SDA for the
  controller's acknowledge bits (not exercised by this scenario).

The drive chosen at a cycle appears on the bus in the **next** cycle (the target's SDA output is registered; this is
also what `Peer.openDrain` and the Python harness in `code/tests/scorec/test_i2c.py` model). That one-cycle delay
matters: the controller samples SDA on the falling edge that ends the acknowledge clock's high phase, so a drive
that is released in the same cycle as that edge would be read as a NACK. The target never drives SCL (no stretch)
and never drives SDA high: the bus is pulled up outside both devices.

## What `okL` decodes

`okL b` is a pure function of the pin samples. It selects SCL/SDA with `Expect.openDrain`, decodes the bus from the
samples only, and requires

* the bit sampled on each SCL rising edge (`Expect.sampleOnEdges`) to be `10000100 1 <b MSB first> 1 0`: address
  byte 0x84 (0x42 + write) and the parameter byte, with the two acknowledge slots *released* by the controller, and
  the stop symbol's rising edge with SDA still low (19 sampled levels: 18 data/acknowledge clocks plus the stop
  symbol's rising edge);
* exactly two SDA changes while SCL is high, a falling one before the first clock (START) and a rising one after the
  18th clock (STOP), with the bus idle high before the START and from the STOP to the horizon;
* the controller never drives either line high (open-drain discipline: `oe` set implies `out` clear);
* every SCL high run ≥ 240 cycles and every low run ≥ 282 cycles, the 100 kHz standard-mode minima t_HIGH ≥ 4.0 µs
  and t_LOW ≥ 4.7 µs at 60 MHz (the program's runs are 300 cycles = 5 µs);
* the program's report: a host read of `HOSTOUT` returns 0 (the transaction completed), a host read of `HOSTSTAT`
  returns bit 1 set (`OUTV`), and the RX stream's first byte is 0x00 — the controller captured `ack_addr = ack_data =
  0` on the two acknowledge clocks. The acknowledge level itself is not in `Pins` (the trace holds the chip's
  outputs, not `uio_in`), so these reports are the observable evidence that the target acknowledged: the controller
  stops after the address clock when it does not see an ACK, and stores the sampled ACK bits in its RX stream.

No cycle of the trace is fixed by the predicate: only the decoded transaction, the timing bounds and the reports are
asserted.

## The address-NACK variant

The program defines one abort path: an address that is not acknowledged ends the transaction (the metadata's
`HOSTOUT = 1`). `nackOkL` proves the same loop with a target configured to never acknowledge: one START, the address
byte `0x84`, no acknowledge, a STOP after the address clock (10 SCL rising edges), and the program's report
`HOSTOUT = 1`, `OUTV` set, `RX[0] = 0x80` (the sampled acknowledge level was high). `i2c_nack` is that theorem for
one data byte (the byte is never sent, so the parameter is irrelevant).
-/

namespace Metronome.E2E.Protocols.I2c

open Metronome.Machine

/-! ## The two open-drain lines -/

/-- SCL (`P0`, `uio_out[0]` / `uio_oe[0]`) as an open-drain bus level: low only while the chip drives it low. -/
def scl (p : Pins) : Nat := Expect.openDrain (Expect.uioOut 0) (Expect.uioOe 0) p

/-- SDA (`P1`, `uio_out[1]` / `uio_oe[1]`) as an open-drain bus level. -/
def sda (p : Pins) : Nat := Expect.openDrain (Expect.uioOut 1) (Expect.uioOe 1) p

/-- The pull-up mask of the two bus lines (`P0`, `P1`). -/
def busMask : Nat := 3

/-- The wired-AND bus level of the two lines: the pull-ups, the chip's open-drain drive (`oe` set, `out` clear) and
the peer's pull-low mask `low` (same formula as `Peer.openDrain`). -/
def busLine (o : Pins) (low : Nat) : Nat :=
  let chipLow := o.2.2 &&& (busMask ^^^ (busMask &&& o.2.1))
  busMask ^^^ (busMask &&& (chipLow ||| low))

/-! ## The transaction the host stages in stream 0 -/

/-- Target address of the proved transaction. -/
def myAddr : Nat := 0x42

/-- The tx-stream bits of one write request: address byte `0x84` (0x42 + W), then `1` for "one data byte", the
parameter byte MSB first, `0` for "no further data byte" and `0` for STOP (the acknowledge bits are driven by the
target on the bus and are not part of the host's stream). 19 bits. -/
def txBits (b : Fin 256) : List Nat :=
  Expect.bitsMsb [myAddr * 2] ++ [1] ++ Expect.bitsMsb [b.val] ++ [0, 0]

/-- Pad a bit list with zeros to a whole number of bytes (the stream length is in bytes). -/
def padToByte (bs : List Nat) : List Nat :=
  bs ++ List.replicate ((8 - bs.length % 8) % 8) 0

/-- The bytes written to data RAM 0x1000 for parameter `b` (3 bytes: the 19 meaningful bits and 5 pad bits). -/
def txBytes (b : Fin 256) : List Nat := Expect.packMsb (padToByte (txBits b))

/-! ## The host timeline after the image load -/

/-- The image load: reset, the SPI replay of `I2cImage.writes`. -/
def preWrites : Image := I2cImage.writes

/-- Length of the shared prefix (the image load). -/
def preLength : Nat := (Stim.boot preWrites 0).length

/-- The controller's report registers and the RX stream (`stream 1`, data RAM 0x400). -/
def hostOutAddr : Nat := 0x2405
def hostStatAddr : Nat := 0x2406
def rxAddr : Nat := 0x1400

/-- The host-side waveform of one parameter, after the image load: stage the tx bits in stream 0, set `S0.LEN`,
rewind `S0`, then write the go byte to `CTRL.HOSTIN`. This is `controller_tx` + the `send_frame_go` host helper of
`code/tests/scorec`. -/
def setupBody (b : Fin 256) : List PinIn :=
  Stim.write 0x1000 (txBytes b) ++
    Stim.write 0x20D3 [(txBytes b).length, 0x00] ++
    Stim.write 0x2452 [0x01] ++
    Stim.write 0x2404 [0x01]

/-- After the transaction: a settle gap (the STOP of a successful write is about 12,150 cycles after the go byte)
and three host reads (the controller's report, its status, and the ACK bits it captured in the RX stream). -/
def post : List PinIn :=
  Stim.idle 12500 ++ Stim.hostRead hostOutAddr 1 ++ Stim.hostRead hostStatAddr 1 ++ Stim.hostRead rxAddr 1

/-- The whole host timeline of one parameter. -/
def body (b : Fin 256) : List PinIn := setupBody b ++ post

/-- Offset of the `HOSTOUT` read inside `body`. -/
def hostOutOffset (b : Fin 256) : Nat :=
  (body b).length - ((Stim.hostRead hostOutAddr 1).length + (Stim.hostRead hostStatAddr 1).length +
    (Stim.hostRead rxAddr 1).length)

/-- Offset of the `HOSTSTAT` read inside `body`. -/
def hostStatOffset (b : Fin 256) : Nat :=
  (body b).length - (Stim.hostRead hostStatAddr 1).length - (Stim.hostRead rxAddr 1).length

/-- Offset of the RX-stream read inside `body`. -/
def rxOffset (b : Fin 256) : Nat := (body b).length - (Stim.hostRead rxAddr 1).length

/-! ## A reactive I2C target -/

/-- Target state. `mode`: 0 idle, 1 address, 2 write (receive), 3 read (transmit), 4 not addressed. `k` counts SCL
rising edges in the current phase, `sh` shifts in the received bits, `rw` is the R/W bit, `cur` the byte being sent
in read mode, `low` the SDA bits the target pulls low (0 or 2) **during the next cycle**. `ps`/`pd` are the bus
levels of the previous cycle, for edge detection. -/
structure Tgt where
  ps : Nat
  pd : Nat
  mode : Nat
  k : Nat
  sh : Nat
  rw : Nat
  cur : Nat
  low : Nat
deriving Repr, Inhabited, DecidableEq

/-- Power-on target state: both lines idle high, not addressed, not driving. -/
def Tgt.init : Tgt := ⟨1, 1, 0, 0, 0, 0, 0, 0⟩

/-- Target configuration: its 7-bit address, the byte it returns on reads, whether it refuses to acknowledge
(the planted "never ACK" fault), and whether it captures the bits on the SCL falling edge (the planted "wrong edge"
fault). -/
structure Cfg where
  my : Nat := 0x42
  rd : Nat := 0xA5
  nack : Bool := false
  fallEdge : Bool := false
deriving Repr, Inhabited

/-- One cycle of the target: it observes the bus (the chip's drive and its own current pull-low mask `q.low`), and
returns its next state. The new `low` is applied to the bus in the following cycle (registered output). Bits are
captured on the SCL rising edge (`fallEdge = false`, the protocol) and the acknowledge/mode decisions are taken on
the opposite edge; `fallEdge = true` is the planted fault that captures on the falling edge, where the controller
has not yet changed SDA (it changes it 150 cycles after the fall). -/
def tgtNext (cfg : Cfg) (q : Tgt) (o : Pins) : Tgt :=
  let line := busLine o q.low
  let s := (line >>> 0) &&& 1
  let d := (line >>> 1) &&& 1
  let startBit := s == 1 && q.ps == 1 && d == 0 && q.pd == 1
  let stopBit := s == 1 && q.ps == 1 && d == 1 && q.pd == 0
  let rise := s == 1 && q.ps == 0
  let fall := s == 0 && q.ps == 1
  let edge := if cfg.fallEdge then fall else rise
  let other := if cfg.fallEdge then rise else fall
  -- START / STOP take precedence, then the bit counter, then the acknowledge/data drive on the other edge
  let q1 : Tgt :=
    if startBit then { q with mode := 1, k := 0, sh := 0, rw := 0, low := 0 }
    else if stopBit then { q with mode := 0, k := 0, low := 0 }
    else if edge then
      if q.mode == 1 || q.mode == 2 then
        { q with k := q.k + 1, sh := if q.k + 1 ≤ 8 then q.sh * 2 + d else q.sh }
      else { q with k := q.k + 1 }
    else q
  let q2 : Tgt :=
    if other then
      if q1.mode == 1 && q1.k == 8 then
        if cfg.nack || (q1.sh >>> 1) != cfg.my then { q1 with mode := 4, low := 0 }
        else { q1 with rw := q1.sh &&& 1, low := 2 }
      else if q1.mode == 1 && q1.k == 9 then
        if q1.rw == 1 then
          { q1 with mode := 3, k := 0, cur := cfg.rd, low := if ((cfg.rd >>> 7) &&& 1) == 1 then 0 else 2 }
        else { q1 with mode := 2, k := 0, sh := 0, low := 0 }
      else if q1.mode == 2 && q1.k == 8 then { q1 with low := 2 }
      else if q1.mode == 2 && q1.k == 9 then { q1 with k := 0, sh := 0, low := 0 }
      else if q1.mode == 3 && q1.k < 8 then
        { q1 with low := if ((q1.cur >>> (7 - q1.k)) &&& 1) == 1 then 0 else 2 }
      else if q1.mode == 3 && q1.k == 8 then { q1 with low := 0 }
      else if q1.mode == 3 && q1.k == 9 then
        { q1 with k := 0, low := if ((q1.cur >>> 7) &&& 1) == 1 then 0 else 2 }
      else q1
    else q1
  { q2 with ps := s, pd := d }

/-- The peer: replay the host timeline of parameter `b` on `ui` (so the program keeps running, including the host
reads at the end) while the target runs on the open-drain bus `uio_in`. The peer state carries the remaining host
waveform (peeled one cycle per step, so the run is linear) and the target state. -/
def peer (b : Fin 256) (cfg : Cfg) : Peer (List PinIn × Tgt) where
  init := (body b, Tgt.init)
  step := fun q o =>
    match q.1 with
    | p :: ps => (Stim.withUio p (busLine o q.2.low), (ps, tgtNext cfg q.2 o))
    | [] => (Stim.withUio Spi.idlePin (busLine o q.2.low), ([], tgtNext cfg q.2 o))

/-! ## Decoding the bus from the samples -/

/-- The cycles at which SDA changed while SCL was high: START (falling) and STOP (rising). -/
def sdaHighChangesFrom (n ps pd : Nat) : List Pins → List Nat
  | [] => []
  | p :: ps' =>
    let s := scl p
    let d := sda p
    (if s == 1 && ps == 1 && d != pd then [n] else []) ++ sdaHighChangesFrom (n + 1) s d ps'

/-- The cycles at which SDA changed while SCL was high. -/
def sdaHighChanges (samples : List Pins) : List Nat :=
  match samples with
  | [] => []
  | p :: ps => sdaHighChangesFrom 1 (scl p) (sda p) ps

/-- The lengths of the maximal runs on which `sel` holds `lvl`. -/
def runLens (sel : Pins → Nat) (lvl : Nat) (samples : List Pins) : List Nat :=
  let rec go (n : Nat) (acc : List Nat) : List Pins → List Nat
    | [] => if n == 0 then acc else acc ++ [n]
    | p :: ps =>
      if sel p == lvl then go (n + 1) acc ps
      else if n == 0 then go 0 acc ps else go 0 (acc ++ [n]) ps
  go 0 [] samples

/-- Every run on which `sel` holds `lvl` is at least `min` cycles long. -/
def runsAtLeast (sel : Pins → Nat) (lvl min : Nat) (samples : List Pins) : Bool :=
  (runLens sel lvl samples).all fun n => min ≤ n

/-- The chip never drives an open-drain line high: on every sample, `uio_out` and `uio_oe` share no set bit. -/
def odClean (samples : List Pins) : Bool :=
  samples.all fun p => (p.2.1 &&& p.2.2) == 0

/-- The bus is idle high (`SCL = SDA = 1`) on every sample before cycle `n`. -/
def idleBefore (n : Nat) (samples : List Pins) : Bool :=
  (samples.take n).all fun p => scl p == 1 && sda p == 1

/-- The bus is idle high on every sample from cycle `n` on. -/
def idleFrom (n : Nat) (samples : List Pins) : Bool :=
  (samples.drop n).all fun p => scl p == 1 && sda p == 1

/-- The levels the controller drives on SDA at the 19 SCL rising edges: the address byte (0x42 + W), the address
acknowledge slot (released: 1), the parameter byte, the data acknowledge slot (released: 1), and the stop symbol's
rising edge, where the controller already holds SDA low (0). -/
def driveBits (b : Fin 256) : List Nat :=
  Expect.bitsMsb [myAddr * 2] ++ [1] ++ Expect.bitsMsb [b.val] ++ [1, 0]

/-- **The bus predicate.** The samples show exactly one START, one write transaction to address 0x42 with the
parameter byte, the two acknowledge slots released by the controller, one STOP, 100 kHz standard-mode minimum
high/low times, an open-drain-clean chip, and the program's report of both acknowledgements (HOSTOUT = 0,
OUTV set, RX-stream ACK bits = 0). -/
def okL (b : Fin 256) (samples : List Pins) : Bool :=
  let rises := Expect.edges scl 0 samples
  let changes := sdaHighChanges samples
  (Expect.sampleOnEdges scl sda 0 samples == driveBits b) &&
    (match changes with
     | [c0, c1] =>
       idleBefore c0 samples && idleFrom c1 samples &&
         (sda (samples.getD c0 (0, 0, 0)) == 0) && (sda (samples.getD c1 (0, 0, 0)) == 1) &&
         (c0 < rises.getD 0 0) && (rises.getD 17 0 < c1)
     | _ => false) &&
    runsAtLeast scl 1 240 samples && runsAtLeast scl 0 282 samples && odClean samples &&
    Expect.hostRead (preLength + hostOutOffset b) 1 samples == [0x00] &&
    Expect.hostRead (preLength + hostStatOffset b) 1 samples == [0x02] &&
    Expect.hostRead (preLength + rxOffset b) 1 samples == [0x00]

/-! ## The closed loop -/

/-- The loop without parameters: the shared prefix, horizon, peer and predicate. -/
def base : Loop (Fin 256) (List PinIn × Tgt) where
  params := []
  pre := Stim.boot preWrites 0
  peer b := peer b {}
  N := preLength + (body 0).length + 400
  okL := okL

/-- Bytes `0..127`. -/
def slice0 : List (Fin 256) := (List.finRange 256).filter fun b => b.val / 128 = 0

/-- Bytes `128..255`. -/
def slice1 : List (Fin 256) := (List.finRange 256).filter fun b => b.val / 128 = 1

/-- The whole parameter space, as the two slices in order. -/
def allParams : List (Fin 256) := slice0 ++ slice1

/-- The first 128 data bytes pass the whole check (real premise checker, every cycle). -/
theorem checkSlice0 : (base.withParams slice0).check startState machPinPremisesB2 = true := by
  native_decide

/-- The last 128 data bytes pass the whole check. -/
theorem checkSlice1 : (base.withParams slice1).check startState machPinPremisesB2 = true := by
  native_decide

section
set_option maxRecDepth 10000

/-- The two slices are all 256 bytes. -/
theorem allParams_eq_finRange : allParams = List.finRange 256 := by decide

end

/-- The concatenated parameter space passes: the two slice facts combined with `Loop.check_append` (kernel
arithmetic on `List.all`, no re-computation of the machine). -/
theorem checkAll : (base.withParams allParams).check startState machPinPremisesB2 = true := by
  show (base.withParams (slice0 ++ slice1)).check startState machPinPremisesB2 = true
  rw [Loop.check_append]
  simp [checkSlice0, checkSlice1]

/-- **The I2C write loop**: one target that ACKs 0x42 and all data bytes; the parameter is the data byte. -/
def loop : Loop (Fin 256) (List PinIn × Tgt) := base.withParams allParams

/-- **I2C write transaction end to end, on the framework.** For every data byte `b` (all 256), the RTL-extracted
cut, started from power-on and driven by the image load, the host's tx-stream staging and go byte, and a reactive
I2C target on the open-drain bus (which ACKs its address 0x42 and the data byte), performs exactly one write
transaction: one START, the address byte `0x84` and the parameter byte on SDA at the 19 SCL rising edges (the two
acknowledge slots released by the controller, the stop symbol's rise with SDA low), 100 kHz standard-mode minimum
high/low times, one STOP, and the bus idle high before and after; and the program reports the completed transaction
(`HOSTOUT = 0`, `OUTV` set) and the two acknowledge levels it sampled (`RX[0] = 0x00`, both low). -/
theorem i2c (tables : ChipCut.Tables) :
    ∀ b ∈ loop.params, loop.okL b (loop.cutTrace b) = true :=
  loop.chip tables checkAll

/-! ## The address-NACK variant -/

/-- The levels the controller drives on SDA at the 10 SCL rising edges when the address is not acknowledged: the
address byte (0x42 + W), the address acknowledge slot (released: 1), and the stop symbol's rising edge with SDA
still low (0). The controller stops after the address clock. -/
def nackDriveBits : List Nat := Expect.bitsMsb [myAddr * 2] ++ [1, 0]

/-- **The NACK predicate.** The samples show one START, one address byte on SDA, the byte not acknowledged (the
controller stops after it: only 10 SCL rising edges), one STOP, the 100 kHz timing bounds, an open-drain-clean
chip, and the program's report of the address NACK (`HOSTOUT = 1`, `OUTV` set, `RX[0] = 0x80`: the sampled
acknowledge level was high). -/
def nackOkL (b : Fin 256) (samples : List Pins) : Bool :=
  let rises := Expect.edges scl 0 samples
  let changes := sdaHighChanges samples
  (Expect.sampleOnEdges scl sda 0 samples == nackDriveBits) &&
    (match changes with
     | [c0, c1] =>
       idleBefore c0 samples && idleFrom c1 samples &&
         (sda (samples.getD c0 (0, 0, 0)) == 0) && (sda (samples.getD c1 (0, 0, 0)) == 1) &&
         (c0 < rises.getD 0 0) && (rises.getD 9 0 < c1)
     | _ => false) &&
    runsAtLeast scl 1 240 samples && runsAtLeast scl 0 282 samples && odClean samples &&
    Expect.hostRead (preLength + hostOutOffset b) 1 samples == [0x01] &&
    Expect.hostRead (preLength + hostStatOffset b) 1 samples == [0x02] &&
    Expect.hostRead (preLength + rxOffset b) 1 samples == [0x80]

/-- The loop with a target that refuses to acknowledge, and the NACK predicate. -/
def nackBase : Loop (Fin 256) (List PinIn × Tgt) where
  params := []
  pre := Stim.boot preWrites 0
  peer b := peer b { nack := true }
  N := preLength + (body 0).length + 400
  okL := nackOkL

/-- The address-NACK loop: one parameter (the data byte is never sent). -/
def nackLoop : Loop (Fin 256) (List PinIn × Tgt) := nackBase.withParams [(0 : Fin 256)]

/-- The address-NACK check passes. -/
theorem checkNack : nackLoop.check startState machPinPremisesB2 = true := by
  native_decide

/-- **I2C address NACK end to end, on the framework.** For a target that never acknowledges, the cut, started from
power-on and driven by the same image load and host timeline, performs one START, the address byte `0x84`, is not
acknowledged, and stops after the address clock (10 SCL rising edges, one STOP); the program reports the address
NACK (`HOSTOUT = 1`, `OUTV` set) and the high acknowledge level it sampled (`RX[0] = 0x80`). -/
theorem i2c_nack (tables : ChipCut.Tables) :
    ∀ b ∈ nackLoop.params, nackLoop.okL b (nackLoop.cutTrace b) = true :=
  nackLoop.chip tables checkNack

end Metronome.E2E.Protocols.I2c
