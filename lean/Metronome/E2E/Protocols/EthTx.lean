import Metronome.E2E.Kit
import Metronome.E2E.Images.EthTx

/-!
# 10 Mbit/s Manchester TX (Ethernet preamble + SFD) on the framework

`code/host2/examples/eth_tx.mas`: line 0 has period 6 (one beat per bit cell at 60 MHz), tap 1 at phase 3 splits the
cell into two halves; stream 0 sends the eight data-RAM bytes at 0x1000 least-significant bit first; thread 0 stages
the next bit once per beat and stops at the end of the stream. `O0 = uio_out[0]` is `b0 ^ (seg & 1)`: the first half
of a cell shows the data bit, the second half its complement, and `O0.OE` is `always`.

The image (`Images/EthTx.lean`) drives the preamble `0x55 ×7` and the SFD `0xD5`. This instance proves the *payload*
parameterization instead: the image's data-RAM write, its stream rewind and its final `L0.CTL` write are moved out of
the shared prefix, so every parameter writes its own eight bytes to data RAM 0..7 (seven `0x55` and one parameter
byte), rewinds the stream and then starts the line. The parameter space is all 256 values of byte 7 (the SFD); with
`0xD5` it is the image's own frame.

## Stimulus order (documented deviation from the image replay)

The image replay is

    program, data RAM 0x1000, stream cfg, O0 cfg, line cfg, thread cfg, REWIND, CTRL.RUN, L0.CTL.

The scenario replays

    program, stream cfg, O0 cfg, line cfg, thread cfg, CTRL.RUN,    -- `pre`, 10,536 cycles (SPI load included)
    data RAM 0x1000 := payload, REWIND := 1, L0.CTL := 1.          -- `body`, 2,492 cycles

i.e. the data-RAM write (1,428 cycles), the `S0.REWIND` write (532 cycles) and the `L0.CTL` write (532 cycles) are
moved to after `CTRL.RUN`; the data-RAM write and the rewind keep the image's relative order (data first, rewind
after). All are ordinary host writes of the same toolchain image at the same addresses. The rewind clears the stream
buffer (`CV = WV = 0`), so the stream's prefetch of data-RAM word 0 reads the payload that was just written; a rewind
before the payload write would leave the first word stale, which is why both moved together (`probe_state.log` in
`data/raw/lean_e2e_ethtx_20261127/` shows `dmem[0..7] = [0x55 ×7, 0xD5]` with the stream buffer still zero after such
an early rewind). Since the moved writes keep their lengths, the `L0.CTL` data byte is still clocked at the same
absolute cycles as in the plain image replay: the line starts at cycle 13013, exactly where the image replay starts
it (`e2e/EthTxExplore.lean`, `data/raw/lean_e2e_ethtx_20261127/`).

## What is proved

For every parameter byte `b` the cut's pins, from power-on, hold

* `O0 = 0` for cycles `0..13012` (line not yet running; `OE` rises at 4426 when `O0.OE` is written);
* from cycle `13013` (the start of cell 0) to the horizon `13451`, `O0` is the Manchester waveform of two leading
  zero cells followed by the 64 payload bits LSB first, three cycles per half cell:
  `O0(n) = bit(cell) ^ (half)`, `cell = ((n - 13013) / 3) / 2`, `half = ((n - 13013) / 3) % 2`, with bit 0 for the
  two leading cells and `0` for bits past the end of the payload. So cell 0's first half (cycles 13013..13015) is
  the leading zero while the line is still settling in, and its second half is high; the first payload bit (`0x55`
  bit 0 = 1) is cell 2.
* Since the payload has 64 bits, the last data cell (bit 63) is cell 65, ending at cycle 13408; from cell 66 on the
  thread has stopped and the still-running line repeats symbol 0 (three low, three high) to the horizon. The
  predicate includes seven of those cells (through cycle 13450).
* `O0.OE = 0` before cycle 4426 and `1` from 4426 to the horizon (`oe always`; the `O0.OE` write completes there).

The predicted bit stream `bitsLsb [0x55 ×7, b]` is the preamble/SFD order of the program (`order lsb`, `len 8`).

## Timing anchors

`pre` loads the image up to and including `CTRL.RUN`; the `L0.CTL` write is the last write of `body` and its data
byte completes at cycle 13016 (`8` lead + `3 * 128` head bytes + `128` data-byte cycles after the transaction starts
at 12496). The cell grid is three cycles early (13013) because the first change of `O0` is the second half of cell 0.
`O0.OE` rises at 4426, when the `O0.OE` write's data byte completes (1,428 cycles earlier than in the plain image
replay, because the data-RAM write that precedes it there is moved to `body`).
-/

namespace Metronome.E2E.Protocols.EthTx

open Metronome.Machine

/-- The image without the data-RAM write (0x1000), the stream rewind (0x2452) and the final `L0.CTL` write (0x2412):
the shared prefix. The rewind follows the payload write in `body`, so the stream's prefetch reads the payload. -/
def preWrites : Image :=
  EthTxImage.writes.filter fun w => w.1 != 0x1000 && w.1 != 0x2452 && w.1 != 0x2412

/-- The eight data-RAM bytes of parameter `b`: seven preamble bytes and the parameter as byte 7. -/
def payload (b : Fin 256) : List Nat := List.replicate 7 0x55 ++ [b.val]

/-- Cycle at which cell 0 starts. -/
def cell0 : Nat := 13013

/-- Cycle at which `O0.OE` becomes 1 (its host write's data byte completes), 1,428 cycles earlier than in the plain
image replay because the data-RAM write that precedes it there is moved to `body`. -/
def oeHigh : Nat := 4426

/-- Horizon: 438 = 146 half cells after cell 0 starts, i.e. 66 data cells and seven trailing symbol-0 cells. -/
def horizon : Nat := 13451

/-- **The Ethernet TX scenario.** -/
def scenario : Scenario (Fin 256) where
  params := List.finRange 256
  pre := Stim.boot preWrites 0
  body b := Stim.write 0x1000 (payload b) ++ Stim.write 0x2452 [0x01] ++ Stim.write 0x2412 [0x01]
  N := horizon
  okL b samples :=
    Expect.wave (Expect.uioOut 0) (Expect.manchester cell0 3 2 (Expect.bitsLsb (payload b))) 0 horizon samples &&
      Expect.wave (Expect.uioOe 0) (fun n => if n < oeHigh then 0 else 1) 0 horizon samples

/-- **Ethernet 10 Mbit/s Manchester TX end to end, on the framework.** For every parameter byte `b`, the cut started
from power-on and driven by the image load plus a host write of `[0x55 ×7, b]` to data RAM 0x1000, a stream rewind
and `L0.CTL := 1`, emits the Manchester preamble/SFD frame on `O0` with `OE` high, three cycles per half cell, then
keeps emitting symbol 0 after the thread stops. -/
theorem eth_tx (tables : ChipCut.Tables) :
    ∀ b ∈ scenario.params, scenario.okL b (scenario.chipTrace b) = true :=
  scenario.chip tables (by native_decide)

end Metronome.E2E.Protocols.EthTx
