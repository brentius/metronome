import Metronome.E2E.Kit
import Metronome.E2E.Images.SpiTarget

/-!
# SPI mode-1 target on the framework

`code/host2/examples/spi_target.mas`: an SPI mode-1 target (CPOL 0, CPHA 1) on follower line 0. The peer controls
the clock: SCK = P0 (`uio_in[0]`), MOSI = P1 (`uio_in[1]`), MISO = O8 (`uo_out[2]`). MISO launches on the SCK rise
(the line's boundary), the controller samples it on the SCK fall; MOSI is captured by the line's edge-sourced tap 0
on the fall. The TX stream sends data RAM `0x10..0x13` = `A5 3C E1 07` MSB first; the RX stream appends the captured
bits to `0x100..`.

The program declares its controller assumptions: `minhalf 8` (smallest edge-to-edge time), `minperiod 20`
(smallest clock period) and `period 40` (MOD, the largest clock period it tolerates). For a symmetric controller
clock with half-period `h` that means `8 ≤ h ≤ 20` (`h ≥ 8` from the half-period spacing and `2h ≤ 40` from MOD);
`minperiod 20` would formally require `h ≥ 10`, so `h = 8, 9` are extra margin beyond the declared assumptions.
`e2e/SpiTargetExplore.lean` measured the machine on a grid: the transfer is correct with premises true at every
tested `h` from 4 to 100 (`4..12`, then `16, 20, 21, 24, 32, 40, 41, 48, 64, 100`), and fails at `h = 2, 3`
(thread 0 cannot stage the next bit before the next rise). This scenario proves the declared range `8..20`, at 32
SCK periods per parameter, plus MOSI data variants at three of the half-periods.

* boot: reset pulse, the SPI load of the image, 8 idle cycles, the doorbell write `0x01` to `0x2403` (stages the
  first MISO bit from the prefetched TX stream), then 12 idle cycles. That is the shared prefix (17,008 cycles).
* body of `(h, mosi)`: a mode-1 peer waveform on `uio_in`: one `h`-cycle low half with MOSI bit 0, then for each of
  the 32 bits `h` cycles high (SCK = 1) and `h` cycles low, MOSI held; the host link stays idle. Then 16 idle cycles
  and a host-link mode-0 read (`0x03`, address `0x1100` = data RAM `0x100`, four dummy bytes) of the RX buffer.
* expected: O8 at each of the 32 SCK falling edges is `A5 3C E1 07` MSB first, and the host read of `0x1100..0x1103`
  returns the MOSI bytes the peer sent (the RX stream captured them), which proves MOSI capture on the pins.
-/

namespace Metronome.E2E.Protocols.SpiTarget

open Metronome.Machine

/-- The bytes the target's TX stream sends (data RAM `0x10..0x13`). -/
def misoBytes : List Nat := [0xA5, 0x3C, 0xE1, 0x07]

/-- The MOSI bytes of the main half-period sweep. -/
def mainMosi : List Nat := [0x5A, 0xC3, 0x00, 0xFF]

/-- Additional MOSI patterns, crossed with a few half-periods (the MISO result must not depend on them). -/
def mosiVariants : List (List Nat) :=
  [[0x00, 0x00, 0x00, 0x00], [0xFF, 0xFF, 0xFF, 0xFF], [0xA5, 0x3C, 0xE1, 0x07],
   [0x0F, 0xF0, 0xAA, 0x55], [0x80, 0x01, 0x7F, 0xFE]]

/-- A controller parameter: the SCK half-period in cycles and the MOSI bytes the peer sends. -/
structure Param where
  half : Nat
  mosi : List Nat
deriving DecidableEq, Repr

/-- One low half carrying MOSI bit 0, then for each bit an `h`-cycle high and an `h`-cycle low half, MOSI held.
The `uio_in` value is SCK in bit 0 and MOSI in bit 1. -/
def peerWave (h : Nat) (mosi : List Nat) : List Nat :=
  let bs := Expect.bitsMsb mosi
  List.replicate h (bs.headD 0 <<< 1) ++
    bs.flatMap fun b => List.replicate h (1 ||| (b <<< 1)) ++ List.replicate h (b <<< 1)

/-- The shared prefix: boot, the doorbell write to `0x2403`, and idle cycles for the trigger to stage bit 0. -/
def pre : List PinIn :=
  Stim.boot SpiTargetImage.writes ++ Stim.write 0x2403 [0x01] ++ Stim.idle 12

/-- One peer body on `uio_in` (the host link idle), then a host read of the RX buffer at data RAM `0x100`. -/
def body (a : Param) : List PinIn :=
  Stim.uio (peerWave a.half a.mosi) ++ Stim.idle 16 ++ Stim.hostRead 0x1100 4

/-- The cycles of the 32 SCK falling edges (relative to the body start), where the controller samples MISO. -/
def fallOffsets (h : Nat) : List Nat := (List.range 32).map fun i => h * (2 * i + 2)

/-- The scenario: every declared half-period of a symmetric controller clock, 32 SCK periods each, plus MOSI data
variants. The predicate samples O8 at every SCK falling edge and reads the captured MOSI bytes back over the host
link. -/
def scenario : Scenario Param where
  params :=
    (List.range 13).map (fun k => ⟨8 + k, mainMosi⟩) ++
      ([8, 12, 20].flatMap fun h => mosiVariants.map fun m => ⟨h, m⟩)
  pre := pre
  body := body
  N := 19256
  okL := fun a s =>
    let misoOk :=
      Expect.sampleAt (Expect.out 2) (fallOffsets a.half |>.map (fun c => pre.length + c)) s ==
        Expect.bitsMsb misoBytes
    let readStart := pre.length + (body a).length - (Stim.hostRead 0x1100 4).length
    let readOk := Expect.hostRead readStart 4 s == a.mosi
    misoOk && readOk

/-- **SPI mode-1 target end to end, on the framework.** For every controller half-period `h` in the declared range
`8..20` (and every MOSI pattern in the parameter space), the RTL-extracted cut, started from power-on and driven by
the image load, the doorbell and the peer's SCK/MOSI waveform, puts `A5 3C E1 07` MSB first on MISO (O8) at the 32
SCK falling edges, and a later host read of `0x1100..0x1103` returns exactly the MOSI bytes the peer sent (so the
bits were captured from the pins into the RX stream). -/
theorem spi_target (tables : ChipCut.Tables) :
    ∀ a ∈ scenario.params, scenario.okL a (scenario.chipTrace a) = true :=
  scenario.chip tables (by native_decide)

end Metronome.E2E.Protocols.SpiTarget
