import Metronome.E2E.Protocol
import Metronome.E2E.Load
import Metronome.E2E.Images.UartTx
import Metronome.E2E.Lift

/-!
# Instance: the UART transmitter (`code/host2/examples/uart_tx.mas`) on all 256 bytes

The program (`uart_tx.mas`, 115200 8N1 on O8 = `uo_out[2]`) is assembled by the Python toolchain into the image
`Metronome.E2E.Images.UartTx`; this file loads that image over SPI at clk/16, waits, writes one byte to
`CTRL.HOSTIN` (0x2404), and states the 8N1 frame that follows on O8. `spec.check` runs the executable machine spec
for all 256 parameter bytes and `protocol_sound_machine` turns the single passing computation into a theorem for
every byte.

## Frame timing

Line 0 is the bit clock: `.line 0 / baud 115200` at 60 MHz gives `inc = 6, mod = 3125, pre = 0`, exactly
115200 Hz (`6/3125 * 60 MHz`). The phase advances by 6 (mod 3125) every cycle it runs and a beat is the wrap, so a
beat lasts `ceil((3125 - p)/6)` cycles from phase `p` and the phase after it is `p + 6*len - 3125`. Starting from
phase 0 the phases at successive beats are 0,1,2,3,4,5,0,... and the beat lengths repeat with period 6:

    521, 521, 521, 521, 521, 520        (sum 3125 cycles = 6 beats, exactly 115200 Hz on average)

A symbol staged in a burst commits at the next beat and the output table drives O8 from the committed symbol, so
every bit on the pin lasts exactly one beat: the nine measured bit lengths (start bit + eight data bits) are a
length-9 window of that period-6 pattern. Which of the six rotations a frame sees depends on the free-running phase
when the byte is taken, so `okL` accepts any of the six. The stop bit is high and merges with the idle line, so only
the nine lengths are measured; after them O8 must stay high to the end of the horizon.

Bit levels: the output table is `lut 1 if b0 == 0 else 0` on symbol bit 0, and the program stages symbol 0 for a
high line, 1 for a low line. So the start bit is low, data bit `i` (LSB first) is `bit i of the byte`, and the stop
bit is high.
-/

namespace Metronome.E2E

open Metronome.Machine Metronome.Machine.Util

namespace UartTx

/-! ## Image and stimulus -/

/-- The image: the ordered host writes of `code/host2/examples/uart_tx.mas` (generated, hashed). -/
def image : Image := UartTxImage.writes

/-- The image loaded over SPI at clk/16, preceded by a reset pulse. -/
def imageWave : List PinIn := Spi.spiLoad image

/-- Idle cycles between the end of the load and the host write. -/
def idleWait : Nat := 8

/-- Everything up to and including the three header bytes of one SPI write to `CTRL.HOSTIN` (0x2404): command `0x02`,
address `0x24`, address `0x04`. `CS_N` is still low, so the parameter's data byte follows in the same transaction.

`opaque` so that the compiled checker evaluates the 14,776-entry array once (a plain `def` of a closed expression is
inlined at every use, which made the naive checker recompute the whole load on every cycle), and so that the kernel
never unfolds it. `UartTxSpec.lean` pins every `opaque` constant here to a transparent value (one `native_decide`
equation each) and restates the end-to-end theorem with transparent definitions and literals only. -/
opaque preludeArr : Array PinIn :=
  (imageWave ++ Spi.idlePins idleWait ++ Spi.frameLead ++
      (Spi.bytePins Spi.halfPeriod 0x02 ++ Spi.bytePins Spi.halfPeriod 0x24 ++
        Spi.bytePins Spi.halfPeriod 0x04)).toArray

/-- Cycles from power-on (with the reset pulse) to the start of the parameter's data byte (14,776). -/
opaque preludeLen : Nat := preludeArr.size

/-- Cycles of the parameter's data byte (128). -/
opaque dataLen : Nat := 8 * 2 * Spi.halfPeriod

/-- Cycles of the transaction tail after the data byte (12: `SCK` low, then `CS_N` high). -/
opaque tailLen : Nat := (Spi.frameTail Spi.halfPeriod).length

/-- First cycle after the host-write transaction: by then the output table has long been written and O8 is high. -/
opaque settle : Nat := preludeLen + dataLen + tailLen

/-- Cycles after `settle` in which the start bit must appear. Two to three beats: the byte is taken at the first
beat after `HOST.INV` is set and its start symbol commits at the following beat (measured 1008 cycles in
`lean/e2e/EvalTrace.lean`). -/
opaque maxWait : Nat := 2600

/-- The horizon: `settle`, the wait for the start bit, the longest possible frame (start, eight data bits and the stop
bit, ten bits of at most 521 cycles) and a margin in which the line must stay high. -/
opaque horizon : Nat := settle + maxWait + 10 * 521 + 512

/-- The pin stimulus of parameter `b`: the image load, the SPI write of `b` to `CTRL.HOSTIN`, then idle. -/
def stim (b : Fin 256) : Nat → PinIn := fun n =>
  if n < preludeLen then preludeArr.getD n Spi.idlePin
  else if n < preludeLen + dataLen then Spi.bytePinAt Spi.halfPeriod b.val (n - preludeLen)
  else if n < settle then (Spi.frameTail Spi.halfPeriod).getD (n - preludeLen - dataLen) Spi.idlePin
  else Spi.idlePin

/-! ## The output predicate -/

/-- O8 = `uo_out[2]` (`pinsOut` puts `OUT[8..13]` on `uo_out[2..7]`). -/
def o8 (p : Pins) : Nat := (p.1 >>> 2) &&& 1

/-- The line generator's beat lengths, from phase 0: five beats of 521 cycles then one of 520 (period 6 beats =
3125 cycles, exactly 115200 Hz at 60 MHz). -/
def beatPattern : List Nat := [521, 521, 521, 521, 521, 520]

/-- Beat length of the `i`-th beat after a frame starts at rotation `k`. -/
def beatLen (k i : Nat) : Nat := beatPattern.getD ((k + i) % 6) 0

/-- Check a run of segments `(level, length)` against the samples, then that the line stays high. -/
def segOk : List (Nat × Nat) → List Pins → Bool
  | [], rest => rest.all (fun p => o8 p == 1)
  | (lvl, len) :: segs, rest =>
      (rest.take len).all (fun p => o8 p == lvl) && segOk segs (rest.drop len)

/-- The 8N1 frame of byte `b` with the ten bit lengths `ds`: start bit low, data bits LSB first, a full-length high
stop bit, then high. -/
def frameOk (b : Nat) (ds : List Nat) (rest : List Pins) : Bool :=
  segOk ((0, ds.getD 0 0) ::
    ((List.range 8).map (fun i => ((b >>> i) &&& 1, ds.getD (i + 1) 0)) ++ [(1, ds.getD 9 0)])) rest

/-- The predicate on the pin trace: O8 is high from `settle` until the first low cycle, which is the start bit and
appears within `maxWait`; the ten bit lengths (start, eight data, stop) are one of the six rotations of the beat
pattern and fit inside the trace; the frame carries `b` LSB first; the stop bit and everything after it to the end of
the trace are high (at least 513 cycles after the stop bit, from the horizon margin). -/
def okAt (settleAt waitFor : Nat) (b : Nat) (samples : List Pins) : Bool :=
  let after := samples.drop settleAt
  match (List.range waitFor).find? (fun j => o8 (after.getD j (0, 0, 0)) == 0) with
  | none => false
  | some j =>
    let t0 := settleAt + j
    let rest := samples.drop t0
    (List.range 6).any fun k =>
      let ds := (List.range 10).map (beatLen k)
      decide (t0 + ds.sum ≤ samples.length) && frameOk b ds rest

/-- The UART predicate at this instance's settle point and start-bit wait (`okAt settle maxWait`). -/
def okL' (b : Nat) (samples : List Pins) : Bool := okAt settle maxWait b samples

/-! ## The specification -/

/-- The UART instance: all 256 bytes, the shared image load, one host write per parameter. -/
def spec : ProtocolSpec (Fin 256) where
  params := List.finRange 256
  stim := stim
  N := horizon
  okL := fun b samples => okL' b.val samples

/-- The machine start state: the canonical abstraction of the cut's reset state with power-on contents (zero
configuration latches, zero program and data memories, zero memory output registers). -/
def start : Machine.State := ChipCut.absChip (ChipCut.resetState ChipCut.Contents.init)

/-- The power-on contents satisfy `ChipCut.InitialConditions`. -/
theorem start_initial : ChipCut.InitialConditions ChipCut.Contents.init where
  ramOwner := rfl
  maskedZero := ChipCut.Discharge.BankWire.maskedZero_zero
  cfgSize := by
    simp [ChipCut.Contents.init, Machine.Config.zero, Machine.Util.bzero, ByteArray.size]

/-- Every byte is a parameter. -/
theorem mem_params (b : Fin 256) : b ∈ spec.params := by
  simp only [spec, List.mem_finRange]

/-! ## The theorems

`uart_tx_machine` is the per-protocol obligation: the single computation `spec.check start machPinPremisesB = true`
(discharged in `Metronome/E2E/UartTxCheck.lean` by `native_decide`) implies, for every byte, the 8N1 frame on O8 and
the machine-side pin premises on every cycle. `uart_tx_chip_ok` composes it with owner B's `chip_pins_upto`: the
same frame appears on the *cut's* pins, i.e. on the pins of the RTL chip. -/

/-- **The UART transmitter, on the machine spec, for every byte.** -/
theorem uart_tx_machine (hcheck : spec.check start machPinPremisesB = true) (b : Fin 256) :
    spec.ok b (fun n => pinsAt start (stim b) n) = true ∧
      ∀ n, n < spec.N → machPinPremisesB (ChipCut.machineStateAt (stim b) start n) (stim b n) = true :=
  protocol_sound_machine spec start machPinPremisesB hcheck b (mem_params b)

/-- **The machine-side pin premises in Prop form** (`MachPinPremises`, what `chip_pins_upto` consumes). -/
theorem uart_tx_premises (hcheck : spec.check start machPinPremisesB = true) (b : Fin 256) :
    ∀ n, n < spec.N →
      MachPinPremises (ChipCut.machineStateAt (stim b) start n) (stim b n) := fun n hn =>
  machPinPremisesB_sound _ _ ((uart_tx_machine hcheck b).2 n hn)

/-- **The cut drives the machine's pins** on this stimulus (owner B's `chip_pins_upto` at this instance). -/
theorem uart_tx_chip_pins (hcheck : spec.check start machPinPremisesB = true) (tables : ChipCut.Tables)
    (b : Fin 256) : ∀ n, n ≤ spec.N →
      ChipCut.pinsOf (ChipCut.cutStateAt (stim b) (ChipCut.resetState ChipCut.Contents.init) n) =
        Machine.pinsOut (ChipCut.machineStateAt (stim b) start n) :=
  chip_pins_upto (stim b) ChipCut.Contents.init tables start_initial spec.N
    (uart_tx_premises hcheck b)
/-- **End to end on the chip, from any discharged machine-level run**: if the output predicate holds on the machine
trace of `b` and the machine-side premises hold on every cycle, then the predicate holds on the *cut's* own `pinsOf`
trace. `tables` are the constant decode-table facts of `ChipCut.Tables`. -/
theorem uart_tx_chip_ok_of (tables : ChipCut.Tables) (b : Fin 256)
    (hok : spec.ok b (fun n => pinsAt start (stim b) n) = true)
    (hprem : ∀ n, n < spec.N → machPinPremisesB (ChipCut.machineStateAt (stim b) start n) (stim b n) = true) :
    spec.okL b ((List.range spec.N).map fun n =>
      ChipCut.pinsOf (ChipCut.cutStateAt (stim b) (ChipCut.resetState ChipCut.Contents.init) n)) = true := by
  have hpins : ∀ n, n ≤ spec.N →
      ChipCut.pinsOf (ChipCut.cutStateAt (stim b) (ChipCut.resetState ChipCut.Contents.init) n) =
        Machine.pinsOut (ChipCut.machineStateAt (stim b) start n) :=
    chip_pins_upto (stim b) ChipCut.Contents.init tables start_initial spec.N
      (fun n hn => machPinPremisesB_sound _ _ (hprem n hn))
  have hm : (List.range spec.N).map (fun n => pinsAt start (stim b) n)
      = (List.range spec.N).map fun n =>
          ChipCut.pinsOf (ChipCut.cutStateAt (stim b) (ChipCut.resetState ChipCut.Contents.init) n) := by
    refine List.map_congr_left (fun n hn => ?_)
    have hn' : n < spec.N := List.mem_range.mp hn
    exact (hpins n (Nat.le_of_lt hn')).symm
  rw [← hm]
  simpa only [ProtocolSpec.ok, pinsAt] using hok

/-- **End to end on the chip: for every byte, the cut's pins carry the 8N1 frame of that byte.** -/
theorem uart_tx_chip_ok (hcheck : spec.check start machPinPremisesB = true) (tables : ChipCut.Tables)
    (b : Fin 256) :
    spec.okL b ((List.range spec.N).map fun n =>
      ChipCut.pinsOf (ChipCut.cutStateAt (stim b) (ChipCut.resetState ChipCut.Contents.init) n)) = true :=
  uart_tx_chip_ok_of tables b (uart_tx_machine hcheck b).1 (uart_tx_machine hcheck b).2

end UartTx

end Metronome.E2E
