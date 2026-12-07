import Metronome.E2E.Kit
import Metronome.E2E.Images.UartRx

/-!
# UART receiver proved robust to baud error

`code/host2/examples/uart_rx.mas`: a 115200 8N1 receiver on P0 = `uio_in[0]` (a v2 port of the v1 example
`code/host/examples/uart_rx.mas`). Line 0 is a 115200 baud beat generator that is armed and idle; the falling edge
of the start bit starts it with phase `PRE` (aligning the beat grid to the start edge). Taps at 25%, 50% and 75% of
the bit sample the pin three times, the input table takes a 2-of-3 majority vote (`in0 maj(a0,a1,a2)`), and thread 0
(triggered by the 75% tap, when all three samples are in) walks start -> 8 data bits -> stop. A good frame pushes the
byte to `HOSTOUT` = 0x2405 (sets `HOSTSTAT` bit 1 = OUTV); a bad stop bit drops the byte and sets F2, then line 0 is
written `CTL = 2` (armed, stopped) to wait for the next start edge.

The peer drives only `uio_in[0]` (the host link `ui` stays idle, `CS_N` high). A frame is sent with per-bit lengths
`round((k+1)·T) - round(k·T)`, `T = (3125/6)·(permille/1000)` cycles, so a fractional baud rate is exact at every
bit boundary; `permille = 1000` is 115200 baud at 60 MHz. Before the start bit the line idles high for a fixed gap.

The measured boundaries of the machine (one-permille search with every-cycle premises true; `e2e/UartRxExplore.lean`,
log in `data/raw/lean_e2e_uartrx_20261127/explore.log`) are: `00 01 55` correct from 944 to 1054
(-5.6% .. +5.4%) and `80 AA` from 937 to 1061 (-6.3% .. +6.1%). At the first failing permille outside that range
the sampling grid has drifted by almost a whole bit by the end of the frame: on the fast side the last data bits
are read from the following bit (`0x55` at 943 samples `0xD5`, `0x80` at 936 samples `0xC0`), on the slow side the
frame is either rejected on a bad stop bit (`00 01 55` at 1055 leave `OUTV` clear) or the late samples read the
previous bit (`AA` at 1062 samples `0x2A`). The proved ±5% sweep stays at least 0.4% inside the strictest measured
edge. `FE` and `FF` are degenerate here (all data bits and the idle line are 1), so they still deliver at
`permille` 900 and 1200; they are in the parameter space but are not evidence of sampling tolerance.

The proved parameter space is all 256 bytes at the nominal rate, a baud-error sweep at 0.5% steps from -5% to +5%
for seven patterns, and six start-phase variants of four bytes. `okL` reads `HOSTSTAT` (expects exactly OUTV = 1,
i.e. a byte was delivered) and `HOSTOUT` (expects `b`) over the host SPI link.

* boot: reset pulse, the SPI image load, 8 idle cycles, then 16 idle-high cycles on the RX line. That is the shared
  prefix (12,824 cycles).
* body of `(b, permille, gap)`: `gap` idle-high cycles, the 8N1 frame of `b` at the sender's bit period, 300
  idle-high cycles, a host read of `HOSTSTAT` (0x2406) and a host read of `HOSTOUT` (0x2405).
-/

namespace Metronome.E2E.Protocols.UartRx

open Metronome.Machine

/-- The sender: the byte, its bit period in thousandths of the nominal 115200 baud period
(`1000` = 520 5/6 cycles), and the idle cycles before the start bit. -/
structure Param where
  byte : Nat
  permille : Nat := 1000
  gap : Nat := 137
deriving DecidableEq, Repr

/-- Round `k` sender bits to a cycle count: `round(k · (3125/6) · permille/1000)`
(nominal bit period 60e6/115200 = 3125/6 cycles). -/
def bitEnd (permille k : Nat) : Nat := (k * (3125 * permille) + 3000) / 6000

/-- The length in cycles of sender bit `k` (bits are `start`, 8 data LSB first, `stop`). -/
def bitLen (permille k : Nat) : Nat := bitEnd permille (k + 1) - bitEnd permille k

/-- The RX line levels of one 8N1 frame, one run per bit at the sender's period. -/
def frameWave (a : Param) : List Nat :=
  let levels := Expect.uartLevels 8 a.byte
  (List.range levels.length).flatMap fun k =>
    List.replicate (bitLen a.permille k) (levels.getD k 0)

/-- `n` cycles of the RX line idling high, host link idle. -/
def idleHigh (n : Nat) : List PinIn := Stim.uio (List.replicate n 1)

/-- The shared prefix: boot (reset + image load + 8 idle cycles) and 16 idle-high cycles on the RX line. -/
def pre : List PinIn := Stim.boot UartRxImage.writes ++ idleHigh 16

/-- The receive mailbox and its status register. -/
def hostOutAddr : Nat := 0x2405
def hostStatAddr : Nat := 0x2406

/-- One peer frame, a settle gap, then a host read of `HOSTSTAT` and one of `HOSTOUT`. -/
def body (a : Param) : List PinIn :=
  idleHigh a.gap ++ Stim.uio (frameWave a) ++ idleHigh 300 ++
    Stim.hostRead hostStatAddr 1 ++ Stim.hostRead hostOutAddr 1

/-- The start cycle of the `HOSTSTAT` read, relative to the body start. -/
def statOffset (a : Param) : Nat :=
  (body a).length - (Stim.hostRead hostOutAddr 1).length - (Stim.hostRead hostStatAddr 1).length

/-- The start cycle of the `HOSTOUT` read, relative to the body start. -/
def outOffset (a : Param) : Nat := (body a).length - (Stim.hostRead hostOutAddr 1).length

/-- Nominal-rate parameters for bytes `lo .. lo + 127` (the slices keep each `native_decide` small). -/
def nominalSlice (lo : Nat) : List Param := (List.range 128).map fun k => ⟨lo + k, 1000, 137⟩

/-- The bytes of the baud-error sweep. -/
def sweepBytes : List Nat := [0x00, 0x01, 0x55, 0x80, 0xAA, 0xFE, 0xFF]

/-- The proved baud-error sweep: 95%, 95.5%, ..., 105% of the nominal bit period. -/
def sweepPermille : List Nat := [950, 955, 960, 965, 970, 975, 980, 985, 990, 995, 1000,
  1005, 1010, 1015, 1020, 1025, 1030, 1035, 1040, 1045, 1050]

/-- The baud-error sweep (seven byte patterns at each period). -/
def sweepParams : List Param :=
  sweepBytes.flatMap fun b => sweepPermille.map fun p => ⟨b, p, 137⟩

/-- Start-phase variants: the idle gap moves the start edge across the machine's sampling grid. -/
def phaseGaps : List Nat := [1, 67, 137, 211, 313, 401]

/-- The start-phase variants at the nominal rate. -/
def phaseParams : List Param :=
  [0x00, 0x55, 0xAA, 0xFF].flatMap fun b => phaseGaps.map fun g => ⟨b, 1000, g⟩

/-- The base scenario (no parameters): the `Scenario` every slice is a `withParams` of. -/
def base : Scenario Param where
  params := []
  pre := pre
  body := body
  N := pre.length + 7050
  okL := fun a s =>
    Expect.hostRead (pre.length + statOffset a) 1 s == [0x02] &&
      Expect.hostRead (pre.length + outOffset a) 1 s == [a.byte]

/-- The parameter space of the proved theorem. -/
def allParams : List Param :=
  nominalSlice 0 ++ (nominalSlice 128 ++ (sweepParams ++ phaseParams))

/-- **The UART receiver scenario.** -/
def scenario : Scenario Param := base.withParams allParams

/-- The four computation slices of `scenario.params`. -/
def slice0 : List Param := nominalSlice 0
def slice1 : List Param := nominalSlice 128
def slice2 : List Param := sweepParams
def slice3 : List Param := phaseParams

/-- Bytes 0..127 at the nominal rate pass the whole check (real premise checker, every cycle). -/
theorem checkSlice0 : (base.withParams slice0).check startState machPinPremisesB2 = true := by
  native_decide

/-- Bytes 128..255 at the nominal rate pass the whole check. -/
theorem checkSlice1 : (base.withParams slice1).check startState machPinPremisesB2 = true := by
  native_decide

/-- The baud-error sweep passes the whole check. -/
theorem checkSlice2 : (base.withParams slice2).check startState machPinPremisesB2 = true := by
  native_decide

/-- The start-phase variants pass the whole check. -/
theorem checkSlice3 : (base.withParams slice3).check startState machPinPremisesB2 = true := by
  native_decide

/-- The concatenated parameter space passes: the four slice facts combined with `Scenario.check_append`. -/
theorem checkAll : scenario.check startState machPinPremisesB2 = true := by
  show (base.withParams (slice0 ++ (slice1 ++ (slice2 ++ slice3)))).check
    startState machPinPremisesB2 = true
  rw [Scenario.check_append, Scenario.check_append, Scenario.check_append]
  simp [checkSlice0, checkSlice1, checkSlice2, checkSlice3]

/-- **UART receiver end to end, on the framework.** For every parameter (all 256 bytes at 115200 baud, seven byte
patterns at every sender bit period from -5% to +5% in 0.5% steps, and six start phases of four bytes), the
RTL-extracted cut, started from power-on and driven by the image load, the peer's 8N1 frame on P0 and two host
reads, delivers that byte to `HOSTOUT` with `OUTV` set. -/
theorem uart_rx (tables : ChipCut.Tables) :
    ∀ a ∈ scenario.params, scenario.okL a (scenario.chipTrace a) = true :=
  scenario.chip tables checkAll

end Metronome.E2E.Protocols.UartRx
