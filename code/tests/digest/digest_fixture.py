"""Deterministic SPI-loaded UART-TX digest fixture (SPEC v2 section 12.2 `MCTL`/`MISR`).

The fixture drives the chip through the ordinary host link (mode-0 SPI, clk/16) only:

1. reset pulse, then the proven `code/host2/examples/uart_tx.mas` image (the same write list the Lean
   `Metronome.E2E.Images.UartTx` module imports);
2. one host write of `0x03` to `DBG.MCTL` (0x2461): bit 1 **clears** `MISR` and bit 0 **enables** the digest, in the
   same write, so the digest starts from a known zero at a known cycle;
3. one host write of the payload byte to `CTRL.HOSTIN` (0x2404) that starts one 8N1 frame on O8;
4. `TAIL` idle cycles (the whole frame plus margin);
5. one host write of `0x00` to `DBG.MCTL`: the digest stops advancing at a known cycle and holds its value;
6. one host read of the four `DBG.MISR` bytes (0x2464..0x2467, little endian).

Everything is counted in chip clock cycles, and every host byte takes exactly 128 cycles (8 bits x 2 x 8), so the two
MCTL writes bracket an exact window of output-pin-register words. The expected signature is the CRC-32/MISR fold

    M' = (M << 1) ^ (M[31] ? 0x04C11DB7 : 0) ^ {10'b0, OEN[7:0], OUT[13:0]}

over the observable pins of the window: `data_of_pins` reconstructs `D` from `(uo_out, uio_out, uio_oe)` alone,
exactly the 22 bits the digest samples.

The Lean side (`Metronome.E2E.Digest`) generates the same waveform from the same image write list; a drift between the
two shows up as a different expected digest in the recorded evidence. The reference cycle model is used here only to
cross-check the cycle alignment of the SPI link, never to define the expected value.
"""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
for p in (ROOT / "sim" / "reference", ROOT / "code" / "host2"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from metronome2 import spi                                        # noqa: E402
from metronome2_tools.asm import assemble_file                   # noqa: E402
from metronome2_tools.image import host_writes, spi_streams       # noqa: E402

HALF = 8                    # SCK half period: 8 cycles low + 8 high = clk/16
HOSTIN = 0x2404
MCTL = 0x2461
MISR = 0x2464
UART_SRC = ROOT / "code" / "host2" / "examples" / "uart_tx.mas"
PAYLOADS = (0x00, 0x55, 0xFF)
TAIL = 8000                 # idle cycles between the HOSTIN write and the MCTL=0 write
TRAIL = 64                  # idle cycles after the MISR read
GAP = 8                     # idle cycles after the image load (`Stim.boot`'s default gap)

# A completed host byte is registered one cycle after the synchronised 8th SCK rising edge, and that edge reaches
# `s2` two cycles after the pad changes: host-write cycle W = rise + 3.
SYNC_AND_WRITE = 3


def image_writes():
    """The ordered host-write list of the UART-TX example (the Lean image module's `writes`)."""
    prog = assemble_file(UART_SRC)
    return [(a, bytes(d)) for a, d, _note in host_writes(prog)]


def image_frames():
    """The merged SPI frames of the image, as `spi_streams` (Lean `Spi.framesOf`)."""
    return spi_streams([(a, d) for a, d in image_writes()])


def waveform(payload: int = 0x55) -> list[tuple[int, int]]:
    """Per cycle `(ui_in, rst_n)` of the whole fixture (uio_in is 0 throughout)."""
    wave: list[tuple[int, int]] = [(spi.IDLE, 0)] * 4      # rst_n low for 4 cycles
    wave += [(spi.IDLE, 1)] * 4                            # release, CS_N high
    for fr in image_frames():
        assert fr[0] == 0x02, fr
        wave += [(u, 1) for u in spi.write_frames((fr[1] << 8) | fr[2], fr[3:], HALF)]
    wave += [(spi.IDLE, 1)] * GAP                       # `Stim.boot`'s idle gap after the load
    wave += [(u, 1) for u in spi.write_frames(MCTL, b"\x03", HALF)]
    wave += [(u, 1) for u in spi.write_frames(HOSTIN, bytes([payload]), HALF)]
    wave += [(spi.IDLE, 1)] * TAIL
    wave += [(u, 1) for u in spi.write_frames(MCTL, b"\x00", HALF)]
    wave += [(u, 1) for u in spi.read_frames(MISR, 4, HALF)]                  # command 0x03 = read
    wave += [(spi.IDLE, 1)] * TRAIL
    return wave


def transactions(wave):
    """Transactions of a `(ui_in, rst_n)` waveform: `{cmd, addr, data, rise}` per CS_N-low span."""
    txs, cur = [], None
    prev_sck, byte, nbits = 0, 0, 0
    for t, (ui, _rst) in enumerate(wave):
        sck, csn, mosi = ui & 1, (ui >> 1) & 1, (ui >> 2) & 1
        if csn:
            if cur is not None:
                txs.append(cur)
                cur = None
            prev_sck, byte, nbits = sck, 0, 0
            continue
        if cur is None:
            cur = {"bits": [], "rise": [], "bitrise": []}
        if sck and not prev_sck:
            byte = (byte << 1) | mosi
            nbits += 1
            cur["bitrise"].append(t)
            if nbits == 8:
                cur["bits"].append(byte)
                cur["rise"].append(t)
                byte, nbits = 0, 0
        prev_sck = sck
    if cur is not None:
        txs.append(cur)
    for tx in txs:
        b = tx["bits"]
        assert len(b) >= 3, b
        tx["cmd"] = b[0]
        tx["addr"] = (b[1] << 8) | b[2]
        tx["data"] = b[3:]
        tx["start"] = tx["rise"][0] - 128          # CS_N falls 8 cycles before the first byte's first rise
        tx["end"] = tx["rise"][-1] + 20            # last byte ends, then 8 low + 4 idle with CS_N high
    return txs


def writes_of(wave):
    """`(addr, bytes, W)` for every completed write byte, `W` = the cycle the chip performs the host write."""
    out = []
    for tx in transactions(wave):
        if tx["cmd"] != 0x02:
            continue
        for k, v in enumerate(tx["data"]):
            out.append((tx["addr"] + k, v, tx["rise"][3 + k] + SYNC_AND_WRITE))
    return out


def schedule(wave):
    """The fixture's defining cycles and the digest window `[lo, hi)` of output-register words."""
    txs = transactions(wave)
    ws = writes_of(wave)
    mctl = [w for w in ws if w[0] == MCTL]
    hostin = [w for w in ws if w[0] == HOSTIN]
    assert len(mctl) == 2 and mctl[0][1] == 0x03 and mctl[1][1] == 0x00, mctl
    assert len(hostin) == 1, hostin
    en, dis = mctl[0][2], mctl[1][2]
    reads = [tx for tx in txs if tx["cmd"] == 0x03 and tx["addr"] == MISR]
    hostin_tx = next(tx for tx in txs if tx["cmd"] == 0x02 and tx["addr"] == HOSTIN)
    assert len(reads) == 1, reads
    return {
        "enable_write": en,          # MEN set, MISR cleared at the end of this cycle
        "hostin_write": hostin[0][2],
        "disable_write": dis,        # last cycle whose D enters the digest
        "read_start": reads[0]["start"],
        "settle": hostin_tx["end"],  # first idle cycle after the HOSTIN write transaction
        "lo": en + 1,                # first D word of the digest
        "hi": dis + 1,               # one past the last D word
        "window": dis - en,
    }


def data_of_pins(uo: int, uio_out: int, uio_oe: int) -> int:
    """`D = {10'b0, OEN[7:0], OUT[13:0]}` from the observable pins alone."""
    out = (((uo >> 2) & 0x3F) << 8) | (uio_out & 0xFF)
    return ((uio_oe & 0xFF) << 14) | out


def misr_next(m: int, d: int) -> int:
    nxt = (m << 1) & 0xFFFFFFFF
    if m >> 31:
        nxt ^= 0x04C11DB7
    return nxt ^ d


def expected(outs, lo: int, hi: int) -> int:
    """The digest over `outs[lo:hi]` (each `(uo_out, uio_out, uio_oe)`), starting from the cleared zero."""
    m = 0
    for t in range(lo, hi):
        m = misr_next(m, data_of_pins(*outs[t]))
    return m


def readback(outs, wave, n: int = 4) -> list[int]:
    """Decode the MISR host read: MISO on each SCK rising edge, MSB first, after the 3 header bytes.

    `outs[t]` is the pin sample of cycle `t`; the chip drives MISO for the whole cycle in which the sampled edge is
    seen, which is the sample `Expect.hostRead` takes in Lean.
    """
    reads = [tx for tx in transactions(wave) if tx["cmd"] == 0x03 and tx["addr"] == MISR]
    assert len(reads) == 1, reads
    bits = [outs[r][0] & 1 for r in reads[0]["bitrise"]]
    bits = bits[24:24 + 8 * n]
    return [int("".join(map(str, bits[8 * j:8 * j + 8])), 2) for j in range(len(bits) // 8)]


def run_model(payload: int = 0x55, verbose: bool = False):
    """Run the reference cycle model on the fixture; return `(schedule, outs, misr_at_freeze, readback)`."""
    from metronome2 import Chip

    wave = waveform(payload)
    sch = schedule(wave)
    chip = Chip()
    outs = [tuple(chip.outputs())]
    for ui, rst in wave:
        outs.append(tuple(chip.step(ui, resolved_uio(), rst)))
    # outs[t] is the pin state of cycle t (the model's `outputs()` after the step that ends at t)
    if verbose:
        print(f"wave {len(wave)} cycles, window {sch['window']} at [{sch['lo']}, {sch['hi']})")
        print(f"enable W={sch['enable_write']}, hostin W={sch['hostin_write']}, disable W={sch['disable_write']}, "
              f"settle={sch['settle']}")
        print(f"O8 frame: {frame_ok(outs, sch['settle'], payload)}")
    frozen = chip.MISR
    got = readback(outs, wave)
    return sch, outs, frozen, got


BEATS = (521, 521, 521, 521, 521, 520)   # 115200 baud line-0 beat lengths at 60 MHz (inc = 6, mod = 3125)


def frame_ok(outs, settle: int, payload: int, wait: int = 2600, beats=BEATS) -> bool:
    """The 8N1 frame of `payload` on O8 (`uo_out[2]`) with one of the six beat rotations, as `Expect.asyncFrame`."""
    o8 = lambda p: (p[0] >> 2) & 1
    t0 = None
    for j in range(wait):
        if settle + j >= len(outs):
            return False
        if o8(outs[settle + j]) == 0:
            t0 = settle + j
            break
    if t0 is None:
        return False
    levels = [0] + [(payload >> i) & 1 for i in range(8)] + [1]
    for rot in range(len(beats)):
        lens = [beats[(rot + i) % len(beats)] for i in range(len(levels))]
        idx, ok = t0, True
        for lvl, ln in zip(levels, lens):
            if idx + ln > len(outs) or any(o8(outs[k]) != lvl for k in range(idx, idx + ln)):
                ok = False
                break
            idx += ln
        if ok and all(o8(p) == 1 for p in outs[idx:]):
            return True
    return False


def resolved_uio() -> int:
    """`uio_in` for every cycle: idle (0) — the UART frame goes out on O8, no peer drives the shared pins."""
    return 0


if __name__ == "__main__":
    sch, outs, frozen, got = run_model(verbose=True)
    want = expected(outs, sch["lo"], sch["hi"])
    print(f"model MISR at freeze: 0x{frozen:08X}")
    print(f"fold over pins:       0x{want:08X}")
    print(f"SPI readback bytes:   {[f'0x{b:02X}' for b in got]}")
    print(f"SPI readback value:   0x{sum(b << (8 * i) for i, b in enumerate(got)):08X}")
