import Metronome.Machine

/-!
# SPI load waveforms (`Image → List PinIn`)

The host link of SPEC v2 §9 is mode-0 SPI on `ui_in[0]` (SCK), `ui_in[1]` (CS_N), `ui_in[2]` (MOSI); the MISO bit is
`uo_out[0]` (§2). A program image is the ordered host-write list of the Python toolchain
(`metronome2_tools.image.build_image`, the `"writes"` field): `(address, bytes)` pairs replayed in order. This file
turns such a list into the pin waveform that loads it, plus a single later write (the UART case writes the byte to
send to `CTRL.HOSTIN`).

Timing and framing, exactly as `sim/reference/metronome2/spi.py` (`write_frames`, the loader the RTL testbench and the
cycle model share) and `lean/machine_smoke.py` drive them:

* reset is asserted for 4 cycles, then released with CS_N high for 4 cycles (SPEC v2 §1: a configuration write in
  the two cycles after `rst_q` rises is ignored; the first byte of an image lands far later);
* a transaction is `CS_N` high for 4 cycles, `CS_N` low for 4 cycles, then each byte MSB first: MOSI is held for
  `halfPeriod` cycles with SCK low and then for `halfPeriod` cycles with SCK high (the slave samples on the rising
  edge), then SCK low for `halfPeriod` cycles with `CS_N` still low, then `CS_N` high for 4 cycles;
* `halfPeriod = 8`, so SCK has period 16 cycles = clk/16, the fastest rate SPEC v2 §9 allows. One byte therefore takes
  128 cycles and consecutive host writes stay ≥ 128 cycles apart, which is the D24 spacing the image relies on.

Consecutive writes whose addresses are contiguous are merged into one transaction (`spi_streams(..., coalesce=True)`
in the toolchain does the same); the writes themselves and their order are untouched, so the loaded state is the same
and D24 still holds because neighbouring bytes are still 128 cycles apart.

Nothing here is proved: a wrong waveform makes `Metronome.E2E.UartTx.spec.check` evaluate to `false`. The waveform is
cross-checked cycle by cycle against `sim/reference/metronome2/spi.py` by `lean/e2e/check_load.py`.
-/

namespace Metronome.E2E

open Metronome.Machine Metronome.Machine.Util

/-- A program image: the ordered host writes, each `(address, bytes)`, replayed in order over the SPI host link. -/
abbrev Image := List (Nat × List Nat)

/-- One SPI write transaction: the start address and the bytes written from it. -/
structure Frame where
  addr : Nat
  data : List Nat
deriving Repr, Inhabited, DecidableEq

namespace Spi

/-- Half an SCK period in clock cycles: SCK has period `2 * halfPeriod = 16` = clk/16. -/
def halfPeriod : Nat := 8

/-- A pin sample with CS_N high (idle), SCK and MOSI low, reset released. -/
def idlePin : PinIn := { ui := 2, uio := 0, rstn := true }

/-- A pin sample with CS_N low, SCK and MOSI low, reset released. -/
def csLowPin : PinIn := { ui := 0, uio := 0, rstn := true }

/-- A pin sample with the given `ui_in` value and reset released. -/
def pin (ui : Nat) : PinIn := { ui := BitVec.ofNat 8 ui, uio := 0, rstn := true }

/-- The `halfPeriod`-cycle low and then `halfPeriod`-cycle high SCK phase of one bit, MOSI held throughout. -/
def bitPins (half mosi : Nat) : List PinIn :=
  List.replicate half (pin mosi) ++ List.replicate half (pin (mosi ||| 1))

/-- Cycle `j` of one byte sent MSB first: MOSI is bit `7 - i` of `b` in bit 0 of its bit period `2 * half`, and SCK is
low in the first `half` cycles and high in the second. Arithmetic (no list indexing) so a whole waveform can be
generated per cycle. -/
def bytePinAt (half b j : Nat) : PinIn :=
  let i := j / (2 * half)
  let mosi := if nbit b (7 - i) then 4 else 0
  pin (if j % (2 * half) < half then mosi else mosi ||| 1)

/-- One byte sent MSB first, mode 0: `8 * 2 * half` cycles. -/
def bytePins (half b : Nat) : List PinIn :=
  (List.range (8 * 2 * half)).map (bytePinAt half b)

/-- `CS_N` high for 4 cycles, then low for 4 cycles with SCK low: the start of a transaction. -/
def frameLead : List PinIn := List.replicate 4 idlePin ++ List.replicate 4 csLowPin

/-- One more `halfPeriod` with SCK low and `CS_N` low, then `CS_N` high for 4 cycles: the end of a transaction. -/
def frameTail (half : Nat) : List PinIn := List.replicate half csLowPin ++ List.replicate 4 idlePin

/-- One mode-0 SPI write transaction, MSB first: lead, the command byte `0x02`, the 16-bit big-endian address, the
data bytes, tail. -/
def framePins (half : Nat) (f : Frame) : List PinIn :=
  frameLead ++ (bytePins half 0x02 ++ bytePins half (f.addr / 256 % 256) ++
    bytePins half (f.addr % 256) ++ f.data.flatMap (bytePins half)) ++ frameTail half

/-- Group the image into transactions, merging consecutive writes whose addresses are contiguous. -/
def framesOf (img : Image) : List Frame :=
  (img.foldl (fun acc (a, d) =>
    match acc with
    | f :: fs => if f.addr + f.data.length = a then { f with data := f.data ++ d } :: fs else ⟨a, d⟩ :: acc
    | [] => [⟨a, d⟩]) []).reverse

/-- The reset pulse: `rst_n` low for 4 cycles, then 4 cycles idle with `rst_n` high (as `machine_smoke.py`). -/
def resetPins : List PinIn :=
  List.replicate 4 { ui := 2, uio := 0, rstn := false } ++ List.replicate 4 idlePin

/-- The waveform that loads `img`: reset pulse, then one SPI transaction per (merged) host write. -/
def spiLoad (img : Image) : List PinIn :=
  resetPins ++ (framesOf img).flatMap (framePins halfPeriod)

/-- The waveform of a single later host write, e.g. a byte to `CTRL.HOSTIN` (0x2404) while the program runs. -/
def hostWrite (addr : Nat) (data : List Nat) : List PinIn := framePins halfPeriod ⟨addr, data⟩

/-- `n` cycles with the link idle (CS_N high, SCK low); the program keeps running. -/
def idlePins (n : Nat) : List PinIn := List.replicate n idlePin

end Spi

end Metronome.E2E
