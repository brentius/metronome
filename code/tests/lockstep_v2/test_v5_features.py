"""Metronome v5 feature demos, full chip from the pins: model checks, sigrok-cli decodes and Icarus RTL lockstep.

Every scenario boots over the real SPI host link (SCK = clk/16, ``Scn(half=8)``) after a reset, writes its
configuration, LCT tables, stream data and (where used) a two-word core program, starts on a pin edge and reads
its results back over SPI (MISO decoded from the pin trace). Pads are modelled physically: a uio pad reads its own
output when the output is enabled, otherwise the external level (testbench pins and pull resistors). Loopbacks are
the same pad, read back by another line.

    D1 tmmask_{0,1}       V4 TMMASK: follower early edge -> TAPMISS set (mask 0) / suppressed (mask 1), W1C
    D2 nec_ir             V3 MOD2 + LCT: NEC IR envelope, 32 data bits with zero core moves; '1' spaces on MOD2
    D3 direct_mod4/2      V1 direct TX -> pad -> direct RX at 15 and 30 Mbit/s, 32 bytes, zero core moves
       duplex             V1 one line, SER_MODE = 3: TX S0 on its pin, RX of the same pin into S1
    D4 usb_fs             12 Mbit/s USB full-speed DATA0 (NRZI + 6-ones stuffing, trailing stuff, SE0 EOP)
       usb_fs_bad         negative: unstuffed NRZI -> RX LCTERR, W1C over SPI
    D5 can                CAN 2.0A at 1 Mbit/s, hardware stuffing TX + destuffing RX, chained 00000-1-1111-0
       can_bad            negative: six equal bits -> RX LCTERR
    D6 hdlc               HDLC 5-ones stuffing TX + RX, FCS-16 checked by an independent decoder
       bmc                biphase mark TX, independent decoder

    python -m pytest code/tests/lockstep_v2/test_v5_features.py -k "not rtl" -v      # model + sigrok-cli
    python -m pytest code/tests/lockstep_v2/test_v5_features.py -k rtl -v            # Icarus full-chip lockstep
    V5_NEC_NOMINAL=1 ...  -k nec_nominal                                             # 60 MHz NEC (~4.4 M cycles)

The RTL test replays the model run's pin stimulus into the full chip (IHP SRAM models zeroed, as the model) with
code/tests/sigrok/capture_tb.v and requires identical uo_out, uio_out and uio_oe on every cycle; the same pin
checks then run on the RTL trace. Build dir: sim_build_v5_features (Git-ignored). Evidence:
data/raw/v5_demos_20261207/{model,rtl}/ by default. Set V5_DEMOS_RAW_DIR to use a different evidence directory.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
for _p in (HERE, ROOT / "sim" / "reference", ROOT / "code" / "host2", ROOT / "code" / "tests" / "sigrok"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from metronome2 import Chip, asm, m, spi  # noqa: E402
from metronome2_tools import v5_tables as vt  # noqa: E402
from scenarios import HM, Scn  # noqa: E402

I = asm.insn
HALF = 8                                   # SCK = clk/16
CYCLE_PS = 16667                           # 60 MHz
RAW = Path(os.environ.get("V5_DEMOS_RAW_DIR", ROOT / "data" / "raw" / "v5_demos_20261207"))
BUILD = HERE / "sim_build_v5_features"
SIGROK = Path(os.environ.get("SIGROK_CLI", str(Path.home() / "tools" / "sigrok-cli" / "sigrok-cli.exe")))
OSS = Path(os.environ.get("OSS_CAD_SUITE", str(Path.home() / "tools" / "oss-cad-suite")))
CTRL = HM["CTRL_BASE"]
DATA = HM["DATA_BASE"]
TX_BASE, RX_BASE = 0x100, 0x400
P0 = 0x01                                  # uio[0]: start pin driven by the testbench


def stream_addr(k):
    return HM["STREAM_BASE"] + m.HOST_STRIDE["STREAM"] * k


def srt_addr(k):
    return HM["SRT_BASE"] + m.HOST_STRIDE["SRT"] * k


def out_addr(o):
    return HM["OUT_BASE"] + m.HOST_STRIDE["OUT"] * o


def thread_addr(t):
    return HM["THREAD_BASE"] + m.HOST_STRIDE["THREAD"] * t


def trt_addr(t):
    return HM["TRT_BASE"] + m.HOST_STRIDE["TRT"] * t


A0 = vt.lut5(lambda i: i & 1)              # input LUT: IN0 = A0 (PINA sampled at tap 0)
NOT_A0 = vt.lut5(lambda i: ~i & 1)


# ============================================================================== scenario harness
class Demo:
    """A pin-level scenario: SPI-booted configuration, pad model, read-backs, marks and checks."""

    def __init__(self, name, ext=0, scale=1):
        self.name = name
        self.scn = Scn(name, half=HALF)
        self.ext = ext                       # external level on released uio pads (pulls, testbench pins)
        self.scale = scale                   # VCD time stretch (1 = real 60 MHz cycles)
        self._pads()
        self.scn.reset()
        self.reads, self.marks = {}, {}
        self.checks, self.controls, self.decodes = [], [], []
        self.wires = {}                      # vcd signal -> uio bit
        self.model_checks = []               # fn(model, trace) on the model only (internal state)

    # ---------------------------------------------------------------- pins
    def _pads(self):
        e = self.ext
        self.scn.uio = lambda t, o, e=e: (o[1] & o[2]) | (e & ~o[2] & 0xFF)

    def drive(self, mask, level):
        self.ext = (self.ext & ~mask) | (mask if level else 0)
        self._pads()

    def mark(self, label):
        self.marks[label] = len(self.scn.steps)

    def idle(self, n):
        self.scn.idle(n)

    # ---------------------------------------------------------------- host link
    def w(self, addr, data):
        self.scn.write(addr, bytes(data))

    def read(self, label, addr, n):
        start = len(self.scn.steps)
        self.scn.read(addr, n)
        self.reads[label] = (start, [st[0] for st in self.scn.steps[start:]], n)

    def line(self, l, **kw):
        self.w(vt.line_addr(l), vt.line_cfg(**kw))

    def arm(self, l, ctl=0x02):
        self.w(vt.lrt_addr(l, vt.LRT_CTL), [ctl])

    def lct(self, k, tab):
        vt.check_table(tab)
        self.w(vt.lct_addr(k), tab)

    def stream(self, k, rx, start, data=b"", length=None, msb=False):
        if not rx and data:
            self.w(DATA + start, data)
        n = len(data) if length is None else length
        self.w(stream_addr(k), [int(rx) | int(msb) << 1, start & 0xFF, start >> 8, n & 0xFF, n >> 8, 0, 0])
        self.w(srt_addr(k) + 2, [1])                                     # rewind

    def out(self, o, line, lut, oe=0xFFFFFFFF, sel=(0, 1, 2)):
        self.w(out_addr(o), [0x04 | line, sel[0] | sel[1] << 2 | sel[2] << 4, 0, 0, *lut.to_bytes(4, "little"),
                             *(oe.to_bytes(4, "little") if o < m.N_OE_PINS else b"\0" * 4)])

    def thread(self, t, core=0, line=0, trig="NONE", pc=0, en=1):
        self.w(thread_addr(t), [core | line << 1 | m.TRIG_ID[trig] << 3, 0, 0, 0, 0])
        self.w(trt_addr(t), [pc, en << 3])

    def program(self, core, words):
        self.scn.program(core, words)

    def start(self, settle=40):
        """Rise on P0 (every line armed with EDGE = P0 rise starts), after a short quiet time."""
        self.idle(settle)
        self.mark("start")
        self.drive(P0, 1)

    def finish(self, extra=()):
        """Common read-backs: CTRL (ERRSUM), LRT.STAT of lines 0/1, plus `extra` (label, addr, n)."""
        self.mark("end")
        for label, addr, n in extra:
            self.read(label, addr, n)
        self.read("ctrl", CTRL, 9)
        self.read("stat0", vt.lrt_addr(0, vt.LRT_STAT), 1)
        self.read("stat1", vt.lrt_addr(1, vt.LRT_STAT), 1)


def decoded(trace, demo, label):
    start, frames, n = demo.reads[label]
    return spi.decode_read(frames, trace["outs"][start:start + len(frames)], n)


def pad(trace, bit, lo=0, hi=None):
    """Level of uio pad `bit` during each cycle (the uio_in the chip saw)."""
    return [(v >> bit) & 1 for v in trace["uio_in"][lo:hi]]


def edges(levels):
    return [i for i in range(1, len(levels)) if levels[i] != levels[i - 1]]


def runs(levels):
    """[(level, length)] run-length encoding."""
    out = []
    for v in levels:
        if out and out[-1][0] == v:
            out[-1][1] += 1
        else:
            out.append([v, 1])
    return [tuple(x) for x in out]


def must_fail(fn):
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError("negative control: the check accepted a mutated trace")


def errsum_zero(trace, demo):
    ctrl = decoded(trace, demo, "ctrl")
    assert ctrl[8] == 0, f"ERRSUM {ctrl[8]:#04x}"
    return ctrl[8]


def no_core_moves(model, lo, hi):
    """No instruction executed in cycles [lo, hi)."""
    inside = [x for x in model.trace if lo <= x[0] < hi]
    assert not inside, f"{len(inside)} core instructions during the payload, first {inside[:3]}"


def flip(trace, bit, cycles):
    """A copy of the trace with pad `bit` inverted on the given cycles (a corrupted wire)."""
    uio = list(trace["uio_in"])
    for t in cycles:
        uio[t] ^= 1 << bit
    return {**trace, "uio_in": uio}


# ============================================================================== D1: V4 TMMASK
def tmmask(mask):
    d = Demo(f"v5_tmmask_{mask}")
    # follower: beat on each accepted P0 rise; tap 0 at phase 50 is never reached before the second edge
    d.line(0, mod=100, t0=50, edge=vt.edge_byte(0, 1, follow=1), tmmask=mask)
    d.arm(0, 0b110)                                                      # ARM + REN
    d.start()
    d.idle(10)
    d.drive(P0, 0)
    d.idle(4)
    d.drive(P0, 1)                                                       # early second edge: a beat before tap 0
    d.idle(20)
    d.mark("end")
    d.read("stat_before", vt.lrt_addr(0, vt.LRT_STAT), 1)
    d.read("ctrl", CTRL, 9)
    d.w(vt.lrt_addr(0, vt.LRT_STAT), [vt.STAT_TAPMISS])                 # W1C
    d.read("stat_after", vt.lrt_addr(0, vt.LRT_STAT), 1)

    def ok(trace):
        before, after = decoded(trace, d, "stat_before")[0], decoded(trace, d, "stat_after")[0]
        errsum = decoded(trace, d, "ctrl")[8]
        want = 0 if mask else vt.STAT_TAPMISS
        assert before == want, f"LRT.STAT {before:#x}, want {want:#x}"
        assert (errsum >> 2) & 1 == (before & 1), f"ERRSUM {errsum:#x}"
        assert after == 0
        return {"tmmask": mask, "lrt_stat": hex(before), "errsum": hex(errsum), "after_w1c": hex(after)}

    d.checks.append(ok)                     # the W1C leaves TAPMISS clear at the end, so no fault remains
    return d


# ============================================================================== D2: NEC IR (MOD2 + LCT)
NEC_ADDR, NEC_CMD = 0x59, 0x16
NEC_UNIT_60MHZ = 33750                     # 562.5 us at 60 MHz
NEC_SCALE = 75                             # default run: unit 450 cycles; VCD stretched x75 (nominal timing)


def nec_ir(scale=NEC_SCALE):
    u = NEC_UNIT_60MHZ // scale
    assert u * scale == NEC_UNIT_60MHZ and u % 2 == 0
    d = Demo("v5_nec_ir" if scale != 1 else "v5_nec_ir_nominal", scale=scale)
    data = vt.nec_stream(NEC_ADDR, NEC_CMD)
    d.stream(0, False, TX_BASE, data)
    d.lct(0, vt.nec_tx_lct())
    d.out(1, 0, vt.lut5(lambda i: i & 1))                                # O1 (uio1): IR envelope, mark = 1
    d.line(0, mod=u, mod2=3 * u // 2, v5=vt.v5_byte(mod2_sel=vt.MOD2_BIT1, ser=vt.SER_TX, lct_en=1,
                                                   lct_mode=vt.LCT_TX))
    d.arm(0)
    d.start()
    frame_units = 7 + 16 + 8 + sum(4 if b else 2 for b in vt.lsb_bits(data[4:])) + 1
    d.idle(frame_units * u + 4 * u)
    d.finish()
    d.wires = {"ir": 1}

    def decode(trace):
        """Independent NEC decoder: pulse widths in units, +-10 %."""
        ir = pad(trace, 1, d.marks["start"], d.marks["end"])
        rl = runs(ir)
        assert rl[0][0] == 0, "idle space first"
        i = 1
        near = lambda n, k: abs(n - k * u) <= 0.1 * k * u               # noqa: E731
        assert rl[i][0] == 1 and near(rl[i][1], 16), f"leader mark {rl[i]}"
        assert rl[i + 1][0] == 0 and near(rl[i + 1][1], 8), f"leader space {rl[i + 1]}"
        bits = []
        i += 2
        for _ in range(32):
            mark, space = rl[i], rl[i + 1]
            assert mark[0] == 1 and near(mark[1], 1), f"bit {len(bits)} mark {mark}"
            if near(space[1], 1):
                bits.append(0)
            elif near(space[1], 3):
                bits.append(1)
            else:
                raise AssertionError(f"bit {len(bits)} space {space}")
            i += 2
        assert rl[i][0] == 1 and near(rl[i][1], 1), f"stop mark {rl[i]}"
        assert len(rl) == i + 2 and rl[-1][0] == 0, "idle after the stop mark"
        b = [sum(bits[8 * k + j] << j for j in range(8)) for k in range(4)]
        assert b[0] ^ b[1] == 0xFF and b[2] ^ b[3] == 0xFF, f"complements {b}"
        return b, rl

    def ok(trace):
        b, rl = decode(trace)
        assert (b[0], b[2]) == (NEC_ADDR, NEC_CMD)
        errsum_zero(trace, d)
        spaces = sorted({r[1] for r in rl[4:-1:2]})
        assert spaces == [u, 3 * u], spaces                              # '1' space = two MOD2 beats
        return {"address": hex(b[0]), "command": hex(b[2]), "unit_cycles": u, "scale": scale,
                "mod": u, "mod2": 3 * u // 2, "data_space_cycles": spaces, "frame_cycles": d.marks["end"] - d.marks["start"]}

    def mutated(trace):                     # one '1' space shortened to two units (MOD2 not applied)
        ir = pad(trace, 1)
        s = d.marks["start"]
        rl = runs(ir[s:d.marks["end"]])
        pos = s + sum(r[1] for r in rl[:3])
        for k in range(3, len(rl) - 2, 2):
            if rl[k + 1][1] > 2 * u:
                t0 = pos + rl[k][1] + 2 * u
                ok(flip(trace, 1, range(t0, t0 + 1 * u)))
                return
            pos += rl[k][1] + rl[k + 1][1]

    d.checks.append(ok)
    d.controls.append(mutated)
    d.model_checks.append(lambda model, trace: no_core_moves(model, 0, len(trace["outs"])) or
                          {"core_instructions": len(model.trace)})
    d.decodes.append(("ir_nec", "ir_nec:ir={ir}:polarity=active-high", nec_sigrok))
    return d


def nec_sigrok(dec):
    want = {"addr": [f"Address: 0x{NEC_ADDR:02X}"], "addr-inv": [f"Address#: 0x{~NEC_ADDR & 0xFF:02X}"],
            "cmd": [f"Command: 0x{NEC_CMD:02X}"], "cmd-inv": [f"Command#: 0x{~NEC_CMD & 0xFF:02X}"],
            "leader-code": ["Leader code"], "stop-bit": ["Stop bit"]}
    got = {k: dec.t("ir_nec", k) for k in want}
    assert got == want, f"sigrok {got} != {want}"
    bits = "".join(dec.t("ir_nec", "bit")).replace("bit: ", "")
    want_bits = "".join(str(b) for b in vt.lsb_bits(vt.nec_stream(NEC_ADDR, NEC_CMD)[4:]))
    assert bits == want_bits, (bits, want_bits)
    assert dec.t("ir_nec", "warning") == [], dec.t("ir_nec", "warning")
    return {k: v[0] for k, v in got.items()}


# ============================================================================== D3: direct TX/RX and duplex
DIRECT_DATA = bytes([0xA5, 0x00, 0xFF, 0x5A, 0x3C, 0xC3, 0x81, 0x7E, 0x12, 0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE,
                     0xF0, 0x0F, 0x1E, 0x2D, 0x4B, 0x96, 0x69, 0x55, 0xAA, 0x01, 0x80, 0xFE, 0x7F, 0xE7, 0x18,
                     0x99, 0x66])                      # bit 0 of the first byte is 1: RX starts on the wire's rise


def direct(mod):
    """S0 -> line 0 direct TX -> O1 pad -> line 1 direct RX (started on the pad's first rise) -> S1."""
    assert DIRECT_DATA[0] & 1
    d = Demo(f"v5_direct_mod{mod}")
    data = DIRECT_DATA
    d.stream(0, False, TX_BASE, data)
    d.stream(1, True, RX_BASE, length=len(data))
    d.out(1, 0, A0)                                                      # O1 = COMMITTED bit 0
    d.line(0, mod=mod, v5=vt.v5_byte(ser=vt.SER_TX, str_sel=0))
    d.line(1, mod=mod, t0=mod // 2, edge=vt.edge_byte(1, 1), pins=0x01, snap=0, lut0=A0,
           v5=vt.v5_byte(ser=vt.SER_RX, str_sel=1))
    d.arm(0)
    d.arm(1)
    d.start()
    d.idle(mod * 8 * len(data) + 200)
    d.finish([("rx", DATA + RX_BASE, len(data))])
    d.wires = {"wire": 1}

    def ok(trace):
        rx = bytes(decoded(trace, d, "rx"))
        assert rx == data, f"RX {rx.hex()} != {data.hex()}"
        wire = pad(trace, 1, d.marks["start"], d.marks["end"])
        first = wire.index(1)
        bits = [wire[first + mod * i + mod // 2] for i in range(8 * len(data))]
        assert bits == vt.lsb_bits(data), "wire bits"
        errsum_zero(trace, d)
        return {"mbit_s": 60 / mod, "bytes": len(data), "first_wire_bit_cycle": d.marks["start"] + first}

    d.checks.append(ok)
    d.controls.append(lambda trace: ok(flip(trace, 1, [d.marks["start"] + pad(trace, 1, d.marks["start"]).index(1)
                                                       + mod * 77 + j for j in range(mod)])))
    d.model_checks.append(lambda model, trace: (no_core_moves(model, 0, len(trace["outs"])),
                                                {"core_instructions": len(model.trace)})[1])
    return d


DUPLEX_MOD = 4                              # 15 Mbit/s: the floor for one-line duplex (see below)


def duplex(mod=DUPLEX_MOD, t0=0):
    """One line, SER_MODE = 3: TX S0 on O1, and RX of the same pad into S1 (STR_SEL ^ 1) at tap 0.

    Pad loopback latency is 4 cycles (COMMITTED -> registered uio_out -> pad -> 2-flop input sync), so bit i is
    readable from beat_i + 4. Tap 0 at phase 0 is fired by the start and then samples on every later beat, i.e. at
    beat_i + MOD: correct for MOD >= 4 (measured: MOD 4 needs T0 = 0; MOD 5 works with T0 0 or 4)."""
    d = Demo("v5_duplex")
    data = DIRECT_DATA[:16]
    d.stream(0, False, TX_BASE, data)
    d.stream(1, True, RX_BASE, length=len(data))
    d.out(1, 0, A0)
    d.line(0, mod=mod, t0=t0, pins=0x01, snap=0, lut0=A0, v5=vt.v5_byte(ser=vt.SER_DUPLEX, str_sel=0))
    d.arm(0)
    d.start()
    d.idle(mod * 8 * len(data) + 200)
    d.finish([("rx", DATA + RX_BASE, len(data))])
    d.wires = {"wire": 1}

    def wire_bits(trace):
        wire = pad(trace, 1, d.marks["start"], d.marks["end"])
        first = wire.index(1)
        return [wire[first + mod * i + mod // 2] for i in range(8 * len(data))], first

    def ok(trace):
        rx = bytes(decoded(trace, d, "rx"))
        assert rx == data, f"RX {rx.hex()} != {data.hex()}"
        assert wire_bits(trace)[0] == vt.lsb_bits(data), "wire bits"
        errsum_zero(trace, d)
        return {"mbit_s": 60 / mod, "tap0": t0, "bytes": len(data)}

    def mutated(trace):
        first = d.marks["start"] + wire_bits(trace)[1]
        ok(flip(trace, 1, range(first + mod * 41, first + mod * 42)))

    d.checks.append(ok)
    d.controls.append(mutated)
    d.model_checks.append(lambda model, trace: (no_core_moves(model, 0, len(trace["outs"])),
                                                {"core_instructions": len(model.trace)})[1])
    return d


# ============================================================================== D4: USB full speed
USB_MOD = 5                                # 12 Mbit/s at 60 MHz
USB_DP, USB_DM = 1, 2                      # O1/uio1 = D+, O2/uio2 = D-
USB_PULL = 1 << USB_DP                     # 1.5 k pull-up on D+ (full-speed device), D- pulled down


def usb_stuffs(bits):
    """Indices (into the data bits) after which a stuff bit follows; the last data index means a trailing stuff."""
    run, at = 0, []
    for i, b in enumerate(bits):
        run = run + 1 if b else 0
        if run == 6:
            at.append(i)
            run = 0
    return at


def _usb_payload():
    """0xFF 0xFF (stuffing) + two bytes chosen so the CRC16 ends in exactly six 1s: a trailing stuff before EOP."""
    for x in range(256):
        for y in range(256):
            p = bytes([0xFF, 0xFF, x, y])
            crc = vt.usb_crc16(p)
            pkt = bytes([0x80, 0xC3]) + p + crc.to_bytes(2, "little")
            bits = vt.lsb_bits(pkt)
            st = usb_stuffs(bits)
            if st and st[-1] == len(bits) - 1 and len(st) >= 3:
                return p
    raise AssertionError("no payload with a trailing stuff")


USB_PAYLOAD = _usb_payload()
USB_PACKET = bytes([0x80, 0xC3]) + USB_PAYLOAD + vt.usb_crc16(USB_PAYLOAD).to_bytes(2, "little")


def usb_fs(stuffing=True):
    """Line 0: LCT0 NRZI + stuffing from S0, symbol {SE0, level}; O1 = D+ = ~level & ~SE0, O2 = D- = level & ~SE0
    (level 0 = J). Line 1: LCT1 NRZI decode + destuffing from D- into S1, started on D-'s first rise (the first
    K of SYNC). EOP: thread 0 (doorbell, before the start) stages SE0; after S.END and the trailing stuff the line
    commits it, MOD2 (selected by symbol bit 1) makes that beat two bit times, and tap 0 (T0 = MOD, enabled only
    under MOD2) triggers thread 1, which stages J and stops. Two instructions in total, none during the packet."""
    name = "v5_usb_fs" if stuffing else "v5_usb_fs_bad"
    d = Demo(name, ext=USB_PULL)
    pkt = USB_PACKET if stuffing else bytes([0x80, 0xC3, 0xFF, 0xFF])
    d.stream(0, False, TX_BASE, pkt)
    d.stream(1, True, RX_BASE, length=len(pkt))
    d.lct(0, vt.usb_tx_lct() if stuffing else vt.usb_tx_nostuff_lct())
    d.lct(1, vt.usb_rx_lct())
    dp = vt.lut5(lambda i: (~i & 1) & (~i >> 1 & 1))
    dm = vt.lut5(lambda i: (i & 1) & (~i >> 1 & 1))
    d.out(USB_DP, 0, dp)
    d.out(USB_DM, 0, dm)
    d.program(0, [I(("IMM", "L.SYM"), pause=1, imm=0b0010),                   # thread 0: stage SE0
                  I(("IMM", "L.SYM"), ("ZERO", "T.STOP"), pause=1, imm=0)])   # thread 1: stage J, stop
    d.thread(0, core=0, line=0, trig="NONE", pc=0)
    d.thread(1, core=0, line=0, trig="L0.TAP0", pc=1)
    d.line(0, mod=USB_MOD, mod2=2 * USB_MOD, t0=USB_MOD,
           v5=vt.v5_byte(mod2_sel=vt.MOD2_BIT1, ser=vt.SER_TX, str_sel=0, lct_en=1, lct_mode=vt.LCT_TX))
    d.line(1, mod=USB_MOD, t0=2, edge=vt.edge_byte(USB_DM, 1), pins=USB_DM, snap=0, lut0=A0,
           v5=vt.v5_byte(ser=vt.SER_RX, str_sel=1, lct_en=1, lct_mode=vt.LCT_RX_DIFF))
    d.w(CTRL, [1])                                                       # RUN (cores)
    d.w(CTRL + 3, [0x01])                                                # doorbell: thread 0
    d.idle(20)
    d.arm(0)
    d.arm(1)
    d.start()
    nbits = len(vt.usb_wire(vt.lsb_bits(pkt)))
    d.idle(USB_MOD * (nbits + 10) + 200)
    d.wires = {"dp": USB_DP, "dm": USB_DM}
    if stuffing:
        d.finish([("rx", DATA + RX_BASE, len(pkt))])
    else:
        d.finish([("rx", DATA + RX_BASE, len(pkt))])
        d.w(vt.lrt_addr(1, vt.LRT_STAT), [vt.STAT_TAPMISS])                 # W1C of the other bit: no effect
        d.read("stat1_tm", vt.lrt_addr(1, vt.LRT_STAT), 1)
        d.w(vt.lrt_addr(1, vt.LRT_STAT), [vt.STAT_LCTERR])                  # W1C LCTERR
        d.read("stat1_after", vt.lrt_addr(1, vt.LRT_STAT), 1)

    def wire_symbols(trace):
        s, e = d.marks["start"], d.marks["end"]
        p, n = pad(trace, USB_DP, s, e), pad(trace, USB_DM, s, e)
        return ["J" if (a, b) == (1, 0) else "K" if (a, b) == (0, 1) else "0" if (a, b) == (0, 0) else "1"
                for a, b in zip(p, n)]

    def usb_decode(trace):
        """Independent USB FS receiver: J/K/SE0 per bit time from the first K, NRZI, destuff, EOP."""
        sym = wire_symbols(trace)
        assert "1" not in sym, "SE1 on the bus"
        first = sym.index("K")
        assert all(x == "J" for x in sym[:first]), "bus idle J before SYNC"
        cells = [sym[first + USB_MOD * i + USB_MOD // 2] for i in range((len(sym) - first) // USB_MOD)]
        eop = cells.index("0")
        assert cells[eop:eop + 3] == ["0", "0", "J"], f"EOP {cells[eop:eop + 3]}"
        assert all(x == "J" for x in cells[eop + 2:]), "idle J after EOP"
        bits, prev, run, raw = [], "J", 0, cells[:eop]
        for c in raw:
            b = int(c == prev)
            prev = c
            if run == 6:
                assert b == 0, "stuff bit missing (bit stuffing error)"
                run = 0
                continue
            run = run + 1 if b else 0
            bits.append(b)
        assert len(bits) % 8 == 0, f"{len(bits)} bits"
        data = vt.pack_lsb(bits)
        return data, raw, first

    def ok(trace):
        data, raw, first = usb_decode(trace)
        assert data == USB_PACKET, data.hex()
        assert data[0] == 0x80 and data[1] == 0xC3
        assert vt.usb_crc16(data[2:-2]) == int.from_bytes(data[-2:], "little")
        assert raw == [("K" if x else "J") for x in vt.usb_wire(vt.lsb_bits(USB_PACKET))]
        rx = bytes(decoded(trace, d, "rx"))
        assert rx == USB_PACKET, f"RX {rx.hex()}"
        assert decoded(trace, d, "stat1")[0] == 0 and decoded(trace, d, "stat0")[0] == 0
        errsum_zero(trace, d)
        st = usb_stuffs(vt.lsb_bits(USB_PACKET))
        return {"packet": USB_PACKET.hex(), "payload": USB_PAYLOAD.hex(), "wire_bits": len(raw),
                "stuff_bits": len(st), "trailing_stuff": st[-1] == 8 * len(USB_PACKET) - 1,
                "sync_cycle": d.marks["start"] + first}

    def bad(trace):
        rx = bytes(decoded(trace, d, "rx"))
        s1, s1_tm, s1_after = (decoded(trace, d, k)[0] for k in ("stat1", "stat1_tm", "stat1_after"))
        assert s1 == vt.STAT_LCTERR, f"LRT1.STAT {s1:#x}"
        assert s1_tm == vt.STAT_LCTERR and s1_after == 0, (s1_tm, s1_after)
        errsum_zero(trace, d)                                            # LCTERR is not in ERRSUM
        must_fail(lambda: usb_decode(trace))                             # the independent receiver rejects it too
        return {"lrt1_stat": hex(s1), "after_w1c_tapmiss": hex(s1_tm), "after_w1c_lcterr": hex(s1_after),
                "rx": rx.hex()}

    if stuffing:
        d.checks.append(ok)
        d.controls += [lambda tr: ok(flip(tr, USB_DP, range(d.marks["start"] + 400, d.marks["start"] + 405))),
                       lambda tr: ok(flip(tr, USB_DM, range(d.marks["start"] + 400, d.marks["start"] + 405)))]
        d.decodes.append(("usb_fs", "usb_signalling:dp={dp}:dm={dm}:signalling=full-speed,"
                                    "usb_packet:signalling=full-speed", usb_sigrok))

        def cores(model, trace):
            first_k = d.marks["start"] + usb_decode(trace)[2]
            eop = first_k + USB_MOD * len(usb_decode(trace)[1])
            no_core_moves(model, first_k, eop)
            assert len(model.trace) == 2, model.trace
            return {"core_instructions": len(model.trace), "instruction_cycles": [x[0] for x in model.trace],
                    "packet_cycles": [first_k, eop]}
        d.model_checks.append(cores)
    else:
        d.checks.append(bad)
        d.model_checks.append(lambda model, trace: {"lcterr_line1": model.lines[1].LCTERR})
    return d


def usb_sigrok(dec):
    crc = f"CRC16: 0x{vt.usb_crc16(USB_PAYLOAD):04X}"
    payload = " ".join(f"{b:02X}" for b in USB_PAYLOAD)
    want = {"sync": ["SYNC: 00000001"], "pid": ["PID: DATA0"], "packet": [f"DATA0 [ {payload} ]"],
            "crc": [crc]}
    got = {"sync": dec.t("usb_packet", "sync-ok"), "pid": dec.t("usb_packet", "pid"),
           "packet": dec.t("usb_packet", "packet-data0"), "crc": dec.t("usb_packet", "crc16-ok")}
    errors = dec.t("usb_packet", "sync-err", "crc16-err", "packet-invalid") + dec.t("usb_signalling", "error")
    assert got == want, f"sigrok {got} != {want}"
    assert errors == [], errors
    assert len(dec.t("usb_signalling", "eop")) == 1
    stuffs = dec.t("usb_signalling", "stuffbit")
    return {**{k: v[0] for k, v in got.items()}, "stuff_bits_seen": len(stuffs), "eop": 1}


# ============================================================================== D5: CAN 2.0A
CAN_MOD = 60                               # 1 Mbit/s
CAN_ID = 0x2A3


def msbs(v, n):
    return [(v >> (n - 1 - i)) & 1 for i in range(n)]


def can_frame(ident, data):
    head = [0] + msbs(ident, 11) + [0, 0, 0] + msbs(len(data), 4) + [b for x in data for b in msbs(x, 8)]
    return head + msbs(vt.can_crc15(head), 15)


def can_stuff_info(frame):
    """(wire, stuff positions in the wire) for SOF..CRC: a complementary bit after five equal bits."""
    wire, pos, run, last = [], [], 0, None
    for b in frame:
        wire.append(b)
        run = run + 1 if b == last else 1
        last = b
        if run == 5:
            pos.append(len(wire))
            wire.append(1 - b)
            run, last = 1, 1 - b
    assert wire == vt.stuff_wire(frame, 5, complement_equal=True)
    return wire, pos


def _can_payload():
    """Data whose stuffed frame has a chained 00000 -> stuff 1 -> 1111 -> stuff 0 and needs no stuff in the tail."""
    for a in range(256):
        for b in range(256):
            frame = can_frame(CAN_ID, [a, b])
            wire, pos = can_stuff_info(frame)
            chain = any(p + 5 in pos and wire[p - 5:p] == [0] * 5 and wire[p] == 1 and wire[p + 1:p + 5] == [1] * 4
                        and wire[p + 5] == 0 for p in pos)
            ones = any(wire[p - 5:p] == [1] * 5 and wire[p] == 0 and p - 6 not in pos for p in pos)
            stream = [1] * 4 + frame + [1, 1]
            if chain and ones and vt.stuff_wire(stream, 5, True) == [1] * 4 + wire + [1, 1]:
                return bytes([a, b])
    raise AssertionError("no CAN payload")


CAN_DATA = _can_payload()
CAN_FRAME = can_frame(CAN_ID, CAN_DATA)
# Stream: symbol bit 0 = "drive dominant" (the OUT LUT inverts it onto the bus), so the all-zero idle symbol is
# recessive bus idle and no core move frames the packet. 4 idle bits + SOF..CRC + CRC delimiter + ACK slot.
CAN_TRUE = [1] * 4 + CAN_FRAME + [1, 1]
CAN_STREAM = vt.pack_msb([1 - b for b in CAN_TRUE])


def can(stuffing=True):
    name = "v5_can" if stuffing else "v5_can_bad"
    d = Demo(name)
    data = CAN_STREAM if stuffing else bytes([0xFF, 0xFF])
    d.stream(0, False, TX_BASE, data, msb=True)
    d.stream(1, True, RX_BASE, length=len(data), msb=True)
    if stuffing:
        d.lct(0, vt.can_tx_lct())
    d.lct(1, vt.can_rx_lct())
    d.out(1, 0, NOT_A0)                                                   # bus level = ~dominant
    d.line(0, mod=CAN_MOD, v5=vt.v5_byte(ser=vt.SER_TX, str_sel=0, lct_en=int(stuffing), lct_mode=vt.LCT_TX_DIFF))
    d.line(1, mod=CAN_MOD, t0=36, pins=0x01, snap=0, lut0=NOT_A0,
           v5=vt.v5_byte(ser=vt.SER_RX, str_sel=1, lct_en=1, lct_mode=vt.LCT_RX_DIFF))
    d.arm(0)
    d.arm(1)
    d.start()
    d.idle(CAN_MOD * (len(CAN_TRUE) + 12 + 12) + 200)
    d.finish([("rx", DATA + RX_BASE, len(data))])
    d.wires = {"can": 1}

    def can_decode(trace):
        """Independent CAN receiver: hard sync on SOF, sample at 50 %, destuff to the CRC, check CRC-15."""
        bus = pad(trace, 1, d.marks["start"], d.marks["end"])
        sof = bus.index(0)
        assert all(bus[:sof]), "recessive idle before SOF"
        sample = lambda i: bus[sof + CAN_MOD * i + CAN_MOD // 2]           # noqa: E731
        bits, raw, run, last, i = [], [], 0, None, 0
        need = 19
        while len(bits) < need:
            b = sample(i)
            raw.append(b)
            i += 1
            if run == 5:
                assert b != last, "stuff error"
                run, last = 1, b
                continue
            run = run + 1 if b == last else 1
            last = b
            bits.append(b)
            if len(bits) == 19:
                dlc = int("".join(map(str, bits[15:19])), 2)
                need = 19 + 8 * dlc + 15
        ident = int("".join(map(str, bits[1:12])), 2)
        dlc = int("".join(map(str, bits[15:19])), 2)
        payload = vt.pack_msb(bits[19:19 + 8 * dlc])
        crc = int("".join(map(str, bits[19 + 8 * dlc:])), 2)
        assert crc == vt.can_crc15(bits[:19 + 8 * dlc]), "CRC-15"
        tail = [sample(i + k) for k in range(10)]
        assert tail == [1] * 10, f"delimiter/ACK/EOF {tail}"              # no ACK (loopback has no receiver ACK)
        return ident, payload, raw

    def ok(trace):
        ident, payload, raw = can_decode(trace)
        assert (ident, payload) == (CAN_ID, CAN_DATA)
        wire, pos = can_stuff_info(CAN_FRAME)
        assert raw == wire
        rx = bytes(decoded(trace, d, "rx"))
        assert rx == CAN_STREAM, f"RX {rx.hex()} != {CAN_STREAM.hex()}"
        assert decoded(trace, d, "stat1")[0] == 0
        errsum_zero(trace, d)
        return {"id": hex(ident), "data": payload.hex(), "crc15": hex(vt.can_crc15(CAN_FRAME[:-15])),
                "frame_bits": len(CAN_FRAME), "wire_bits": len(wire), "stuff_positions": pos}

    def bad(trace):
        s1 = decoded(trace, d, "stat1")[0]
        assert s1 == vt.STAT_LCTERR, f"LRT1.STAT {s1:#x}"
        errsum_zero(trace, d)
        return {"lrt1_stat": hex(s1)}

    if stuffing:
        d.checks.append(ok)
        d.controls.append(lambda tr: ok(flip(tr, 1, range(d.marks["start"] + 200 + CAN_MOD * 30,
                                                           d.marks["start"] + 200 + CAN_MOD * 31))))
        d.decodes.append(("can", f"can:can_rx={{can}}:nominal_bitrate={60_000_000 // CAN_MOD}", can_sigrok))
    else:
        d.checks.append(bad)
    d.model_checks.append(lambda model, trace: (no_core_moves(model, 0, len(trace["outs"])),
                                                {"core_instructions": len(model.trace)})[1])
    return d


def can_sigrok(dec):
    crc = vt.can_crc15(CAN_FRAME[:-15])
    want = {"id": [f"Identifier: {CAN_ID} (0x{CAN_ID:x})"], "dlc": [f"Data length code: {len(CAN_DATA)}"],
            "data": [f"Data byte {i}: 0x{b:02x}" for i, b in enumerate(CAN_DATA)],
            "crc": [f"CRC-15 sequence: 0x{crc:04x}"], "ack": ["ACK slot: NACK"], "eof": ["End of frame"]}
    got = {"id": dec.t("can", "id"), "dlc": dec.t("can", "dlc"), "data": dec.t("can", "data"),
           "crc": dec.t("can", "crc-sequence"), "ack": dec.t("can", "ack-slot"), "eof": dec.t("can", "eof")}
    assert got == want, f"sigrok {got} != {want}"
    assert dec.t("can", "warning") == [], dec.t("can", "warning")
    return {k: v if len(v) > 1 else v[0] for k, v in got.items()}


# ============================================================================== D6: HDLC and BMC
HDLC_MOD = 6
HDLC_INFO = bytes([0x7E, 0x7D, 0xFF, 0x3E, 0x1F, 0xF8, 0x7C, 0x00]) + b"v5"
HDLC_BODY = bytes([0xFF, 0x03]) + HDLC_INFO                 # address 0xFF (bit 0 = 1: RX starts on the rise)
HDLC_FRAME = HDLC_BODY + vt.hdlc_fcs16(HDLC_BODY).to_bytes(2, "little")


def hdlc():
    """Body + FCS-16 with 5-ones stuffing (line 0, LCT0) -> O1 pad -> destuffing (line 1, LCT1) -> S1.
    Flags are not part of this demo: an unstuffed 0x7E needs a framer, which the 16-entry LCT does not have."""
    d = Demo("v5_hdlc")
    d.stream(0, False, TX_BASE, HDLC_FRAME)
    d.stream(1, True, RX_BASE, length=len(HDLC_FRAME))
    d.lct(0, vt.hdlc_tx_lct())
    d.lct(1, vt.hdlc_rx_lct())
    d.out(1, 0, A0)
    d.line(0, mod=HDLC_MOD, v5=vt.v5_byte(ser=vt.SER_TX, lct_en=1, lct_mode=vt.LCT_TX))
    d.line(1, mod=HDLC_MOD, t0=HDLC_MOD // 2, edge=vt.edge_byte(1, 1), pins=0x01, snap=0, lut0=A0,
           v5=vt.v5_byte(ser=vt.SER_RX, str_sel=1, lct_en=1, lct_mode=vt.LCT_RX))
    d.arm(0)
    d.arm(1)
    d.start()
    wire_bits = len(vt.stuff_wire(vt.lsb_bits(HDLC_FRAME)))
    d.idle(HDLC_MOD * (wire_bits + 8) + 200)
    d.finish([("rx", DATA + RX_BASE, len(HDLC_FRAME))])
    d.wires = {"wire": 1}

    def hdlc_decode(trace):
        """Independent: sample at mid-bit from the first rise, remove a 0 after five 1s, check FCS residue."""
        wire = pad(trace, 1, d.marks["start"], d.marks["end"])
        first = wire.index(1)
        n = wire_bits
        raw = [wire[first + HDLC_MOD * i + HDLC_MOD // 2] for i in range(n)]
        bits, run = [], 0
        for b in raw:
            if run == 5:
                assert b == 0, "six 1s inside the body"
                run = 0
                continue
            run = run + 1 if b else 0
            bits.append(b)
        frame = vt.pack_lsb(bits)
        assert vt.hdlc_fcs16(frame[:-2]) == int.from_bytes(frame[-2:], "little"), "FCS"
        return frame, raw

    def ok(trace):
        frame, raw = hdlc_decode(trace)
        assert frame == HDLC_FRAME
        assert raw == vt.stuff_wire(vt.lsb_bits(HDLC_FRAME))
        rx = bytes(decoded(trace, d, "rx"))
        assert rx == HDLC_FRAME, f"RX {rx.hex()}"
        assert decoded(trace, d, "stat1")[0] == 0
        errsum_zero(trace, d)
        return {"frame": frame.hex(), "fcs": hex(vt.hdlc_fcs16(HDLC_BODY)), "wire_bits": len(raw),
                "stuff_bits": len(raw) - 8 * len(frame)}

    d.checks.append(ok)
    d.controls.append(lambda tr: ok(flip(tr, 1, range(d.marks["start"] + 300, d.marks["start"] + 306))))
    d.model_checks.append(lambda model, trace: (no_core_moves(model, 0, len(trace["outs"])),
                                                {"core_instructions": len(model.trace)})[1])
    return d


BMC_MOD = 4                                 # one beat per half bit: 7.5 Mbit/s
BMC_DATA = bytes([0xB2, 0x0F, 0x00, 0xFF, 0x5A])


def bmc():
    d = Demo("v5_bmc")
    d.stream(0, False, TX_BASE, BMC_DATA)
    d.lct(0, vt.bmc_tx_lct())
    d.out(1, 0, A0)
    d.line(0, mod=BMC_MOD, v5=vt.v5_byte(ser=vt.SER_TX, lct_en=1, lct_mode=vt.LCT_TX))
    d.arm(0)
    d.start()
    d.idle(BMC_MOD * 2 * (8 * len(BMC_DATA) + 4) + 100)
    d.finish()
    d.wires = {"bmc": 1}

    def bmc_decode(trace):
        """Independent: a transition at every cell boundary, a mid-cell transition = 1; cell = 2 x MOD."""
        wire = pad(trace, 1, d.marks["start"], d.marks["end"])
        first = wire.index(1)
        cell = 2 * BMC_MOD
        bits = []
        for k in range(8 * len(BMC_DATA)):
            a = wire[first + cell * k + cell // 4]
            b = wire[first + cell * k + 3 * cell // 4]
            prev = wire[first + cell * k - cell // 4]
            assert a != prev, f"cell {k}: no boundary transition"
            bits.append(int(a != b))
        return vt.pack_lsb(bits), wire[first - 1:first + cell * 8 * len(BMC_DATA)]

    def ok(trace):
        data, w = bmc_decode(trace)
        assert data == BMC_DATA, data.hex()
        errsum_zero(trace, d)
        return {"data": data.hex(), "half_bit_cycles": BMC_MOD}

    def mutated(trace):                     # second half of cell 5 inverted (a 0 read as 1 or vice versa)
        s = d.marks["start"]
        first = s + pad(trace, 1, s).index(1)
        cell = 2 * BMC_MOD
        ok(flip(trace, 1, range(first + 5 * cell + cell // 2, first + 6 * cell)))

    d.checks.append(ok)
    d.controls.append(mutated)
    d.model_checks.append(lambda model, trace: (no_core_moves(model, 0, len(trace["outs"])),
                                                {"core_instructions": len(model.trace)})[1])
    return d


SCENARIOS = {
    "tmmask_0": lambda: tmmask(0), "tmmask_1": lambda: tmmask(1),
    "nec_ir": nec_ir,
    "direct_mod4": lambda: direct(4), "direct_mod2": lambda: direct(2), "duplex": duplex,
    "usb_fs": usb_fs, "usb_fs_bad": lambda: usb_fs(False),
    "can": can, "can_bad": lambda: can(False),
    "hdlc": hdlc, "bmc": bmc,
}


# ============================================================================== model run, VCD, sigrok-cli
def run_model(demo):
    model = Chip()
    n = len(demo.scn.steps)
    ui_b, uio_b, rst_b, outs = bytearray(n), bytearray(n), bytearray(n), []
    last = (0, 0, 0)
    for t, (ui, hi, uio, rst_n) in enumerate(demo.scn.steps):
        uio = uio(t, last) if callable(uio) else uio
        hi = hi(t, last) if callable(hi) else hi
        ui = (ui & 0x07) | (hi & 0xF8)
        last = tuple(model.step(ui, uio & 0xFF, rst_n))
        outs.append(last)
        ui_b[t], uio_b[t], rst_b[t] = ui, uio & 0xFF, rst_n
    return {"outs": outs, "uio_in": bytes(uio_b), "ui_in": bytes(ui_b), "rst_n": bytes(rst_b), "model": model}


def faults(model):
    return {"tapmiss": sum(x.TAPMISS for x in model.lines), "late": sum(x.LATE for x in model.threads),
            "overrun": sum(x.OVR for x in model.threads), "starved": sum(x.STARVED for x in model.mem.streams),
            "conflict": model.ctrl.CONFLICT, "memhaz": model.ctrl.MEMHAZ, "cwovr": model.ctrl.CWOVR,
            "contract": len(model.contract_violations)}


def evaluate(demo, trace):
    facts = {}
    for fn in demo.checks:
        facts.update(fn(trace) or {})
    for fn in demo.controls:
        must_fail(lambda fn=fn: fn(trace))
    facts["negative_controls"] = len(demo.controls)
    return facts


def write_vcd(path, demo, trace):
    """Pads named in demo.wires, from the start mark to the end mark (before the read-backs)."""
    lo, hi = demo.marks["start"] - 200, demo.marks["end"]
    sig = {name: pad(trace, bit, lo, hi) for name, bit in demo.wires.items()}
    step = CYCLE_PS * demo.scale
    names = list(sig)
    ids = {s: chr(33 + i) for i, s in enumerate(names)}
    out = ["$date 2026-12-07 $end", "$version metronome test_v5_features.py $end",
           f"$comment {demo.name} cycles {lo}..{hi}, one sample per cycle, {step} ps per cycle "
           f"(time scale x{demo.scale}) $end", "$timescale 1ps $end", "$scope module metronome $end",
           *[f"$var wire 1 {ids[s]} {s} $end" for s in names], "$upscope $end", "$enddefinitions $end",
           "#0", "$dumpvars", *[f"{sig[s][0]}{ids[s]}" for s in names], "$end"]
    changes = {}
    for s in names:
        for t in edges(sig[s]):
            changes.setdefault(t, []).append(f"{sig[s][t]}{ids[s]}")
    for t in sorted(changes):
        out.append(f"#{t * step}")
        out += changes[t]
    out.append(f"#{(hi - lo) * step}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(out) + "\n", encoding="ascii", newline="\n")


class Decoded:
    def __init__(self, rows):
        self.rows = rows

    def t(self, decoder, *classes):
        return [r[4] for r in self.rows if r[2] == decoder and r[3] in classes]

    def seq(self, decoder, *classes):
        return [(r[3], r[4]) for r in self.rows if r[2] == decoder and r[3] in classes]


ROW = re.compile(r"^(\d+)-(\d+) ([a-z0-9_\-]+)-\d+: ([^:]+): (.*)$")
BENIGN = ("sr: input/vcd: Suspiciously low", "sr: input/vcd: Suggest higher downsample")


def sigrok(vcd, pd, log, scale):
    spec = re.sub(r"\{(\w+)\}", r"metronome.\1", pd)
    argv = [str(SIGROK), "-i", str(vcd), "-I", f"vcd:downsample={CYCLE_PS * scale}", "-P", spec,
            "--protocol-decoder-ann-class", "--protocol-decoder-samplenum"]
    done = subprocess.run(argv, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=600)
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(f"argv: {json.dumps(argv)}\nexit: {done.returncode}\n--- stderr\n{done.stderr}--- stdout\n"
                   f"{done.stdout}", encoding="utf-8")
    bad = [x for x in done.stderr.splitlines() if x.strip() and not x.startswith(BENIGN)]
    if done.returncode or bad:
        raise RuntimeError(f"sigrok-cli exit {done.returncode}: {bad[:5]} (log {log})")
    rows = []
    for line in done.stdout.splitlines():
        mt = ROW.match(line)
        if mt:
            rows.append((int(mt[1]), int(mt[2]), mt[3], mt[4], mt[5].rstrip()))
        elif line.strip():
            raise RuntimeError(f"unparsed sigrok line {line!r} (log {log})")
    return Decoded(rows)


def run_decodes(demo, trace, outdir):
    facts = {}
    if not demo.decodes:
        return facts
    vcd = outdir / f"{demo.name}.vcd"
    write_vcd(vcd, demo, trace)
    for label, pd, check in demo.decodes:
        facts[f"sigrok_{label}"] = check(sigrok(vcd, pd, outdir / "logs" / f"{demo.name}.{label}.log", demo.scale))
    return facts


# ============================================================================== model tests
def _model(name, demo=None):
    demo = demo or SCENARIOS[name]()
    t0 = time.time()
    trace = run_model(demo)
    wall = time.time() - t0
    model = trace["model"]
    got = faults(model)
    allowed = getattr(demo, "expect_faults", {})
    assert {k: v for k, v in got.items() if v != allowed.get(k, 0)} == {}, f"runtime faults {got}"
    facts = evaluate(demo, trace)
    for fn in demo.model_checks:
        facts.update(fn(model, trace) or {})
    return demo, trace, facts, wall


@pytest.mark.parametrize("name", list(SCENARIOS))
def test_v5_model(name):
    demo, trace, facts, wall = _model(name)
    outdir = RAW / "model"
    facts.update(run_decodes(demo, trace, outdir) if shutil.which(str(SIGROK)) or SIGROK.exists() else {})
    summary = {"scenario": demo.name, "source": "model", "cycles": len(trace["outs"]),
               "payload_cycles": demo.marks["end"] - demo.marks["start"], "spi_sck": "clk/16",
               "model_wall_s": round(wall, 1), "facts": facts}
    outdir.mkdir(parents=True, exist_ok=True)
    (outdir / f"{demo.name}_summary.json").write_text(json.dumps(summary, indent=2, default=str))
    save_pins(outdir / f"{demo.name}_pins.bin.gz", trace)
    if demo.wires:
        write_vcd(outdir / f"{demo.name}.vcd", demo, trace)


def save_pins(path, trace):
    """Raw per-cycle evidence, concatenated byte streams: uo_out, uio_out, uio_oe, ui_in, uio_in, rst_n."""
    import gzip
    with gzip.GzipFile(path, "wb", mtime=0) as f:
        for k in range(3):
            f.write(bytes(o[k] for o in trace["outs"]))
        for key in ("ui_in", "uio_in", "rst_n"):
            f.write(bytes(trace[key]))


NOMINAL = pytest.mark.skipif(os.environ.get("V5_NEC_NOMINAL") != "1",
                             reason="nominal 60 MHz NEC (~4.4 M cycles): set V5_NEC_NOMINAL=1")


@NOMINAL
def test_v5_model_nec_nominal():
    demo, trace, facts, wall = _model("nec_nominal", nec_ir(scale=1))
    outdir = RAW / "model"
    facts.update(run_decodes(demo, trace, outdir))
    summary = {"scenario": demo.name, "source": "model", "cycles": len(trace["outs"]),
               "payload_cycles": demo.marks["end"] - demo.marks["start"], "model_wall_s": round(wall, 1),
               "facts": facts}
    (outdir / f"{demo.name}_summary.json").write_text(json.dumps(summary, indent=2, default=str))
    save_pins(outdir / f"{demo.name}_pins.bin.gz", trace)


# ============================================================================== RTL lockstep (Icarus, capture_tb)
_image = []


def _rtl_image():
    import vcd_export as vx
    if not _image:
        reuse = os.environ.get("V5_REUSE_BUILD") == "1" and (BUILD / "capture.vvp").exists()
        _image.append(BUILD / "capture.vvp" if reuse else vx.build_rtl(BUILD))
    return _image[0]


ICARUS = pytest.mark.skipif(not (OSS / "bin" / "iverilog.exe").exists() and shutil.which("iverilog") is None,
                            reason="needs Icarus (OSS CAD Suite)")


@ICARUS
@pytest.mark.parametrize("name", list(SCENARIOS))
def test_v5_rtl_lockstep(name):
    _rtl(name)


@ICARUS
@NOMINAL
def test_v5_rtl_nec_nominal():
    _rtl("nec_nominal", nec_ir(scale=1))


def _rtl(name, demo=None):
    """Replay the model run's pins into the full-chip RTL; outputs must match every cycle; then the pin checks
    (decoders, SPI read-backs, negative controls) and sigrok-cli run on the RTL trace."""
    import vcd_export as vx
    demo, mtrace, _, _ = _model(name, demo)
    image = _rtl_image()
    outdir = RAW / "rtl"
    n = len(mtrace["outs"])
    uo, uio, oe = (bytes(o[k] for o in mtrace["outs"]) for k in range(3))
    mt = vx.Trace(demo.name, "model", mtrace["ui_in"], mtrace["uio_in"], mtrace["rst_n"], uo, uio, oe, 0, n)
    t0 = time.time()
    rt = vx.run_rtl(image, mt, BUILD / "work")                         # raises on the first differing cycle
    wall = time.time() - t0
    rtrace = {"outs": list(zip(rt.uo, rt.uio, rt.oe)), "uio_in": rt.stim_uio, "ui_in": rt.stim_ui,
              "rst_n": rt.stim_rst, "model": mtrace["model"]}
    facts = evaluate(demo, rtrace)
    facts.update(run_decodes(demo, rtrace, outdir))
    summary = {"scenario": demo.name, "source": "rtl", "cycles": n, "mismatches": 0, "sim_wall_s": round(wall, 1),
               "spi_sck": "clk/16", "sram": "IHP behavioural models, zeroed", "facts": facts}
    outdir.mkdir(parents=True, exist_ok=True)
    (outdir / f"{demo.name}_summary.json").write_text(json.dumps(summary, indent=2, default=str))
    save_pins(outdir / f"{demo.name}_pins.bin.gz", rtrace)


# ============================================================================== v5 audit counterexamples (Delegate 3C)
# Four model/RTL edge cases found by the v5 audit and fixed in the model (sim/reference/metronome2). Each scenario
# replays its counterexample from the pins; the RTL lockstep requires identical pins on every cycle, and the SPI
# read-backs put the diverging state on MISO. Model unit tests: code/tests/md2/test_v5_model.py::test_audit_*.
DBG_BASE = HM["DBG_BASE"]
P1 = 0x02                                  # uio[1]


def _probe(demo, hit):
    """Run the model over the demo's stimulus; return the first cycle t at which hit(model) holds before step t."""
    model, last = Chip(), (0, 0, 0)
    for t, (ui, hi, uio, rst_n) in enumerate(demo.scn.steps):
        if hit(model):
            return t
        uio = uio(t, last) if callable(uio) else uio
        hi = hi(t, last) if callable(hi) else hi
        last = tuple(model.step((ui & 0x07) | (hi & 0xF8), uio & 0xFF, rst_n))
    return None


def audit_cfg_pipe_host_start_race():
    """MAJOR 1: a core config write (CW.D: LINE0.T0 := 5) lands at the end of the very cycle in which a host
    LRT0.CTL write starts the line. The start must judge FIRED with the cycle-t T0 = 0 (FIRED = 001)."""
    t0_addr, ctl_addr = vt.line_addr(0, 0x04), vt.lrt_addr(0, vt.LRT_CTL)

    def build(x):
        d = Demo("v5_audit_cfg_pipe_host_start_race")
        d.line(0, inc=0, mod=8, t0=0, edge=0, pins=0x01)                  # no edge start; PINA = P1
        d.program(0, [I(("IMM", "CW.AL"), imm=t0_addr & 0xFF), I(("IMM", "CW.AH"), imm=t0_addr >> 8),
                      I(("IMM", "CW.D"), imm=5), I(("ZERO", "T.STOP"), pause=1)])
        d.thread(0, core=0, line=0, trig="PINA.RISE")
        d.w(CTRL, [1])                                                   # RUN_global
        d.idle(40)
        if x is not None:                                                # P1 rises at cycle x (absolute)
            d.scn.uio = lambda t, o, x=x: (o[1] & o[2]) | ((P1 if t >= x else 0) & ~o[2] & 0xFF)
        d.mark("start")
        d.arm(0, 0x01)                                                   # host start: RUN := 1
        d.idle(60)
        d.finish([("ctl", ctl_addr, 1)])
        return d

    host_w = lambda mdl: mdl.host.WR is not None and mdl.host.ADDR == ctl_addr                  # noqa: E731
    lands = lambda mdl: (t0_addr, 5) in mdl.cfg_pipe                         # the core write  # noqa: E731
    c = _probe(build(None), host_w)
    x0 = c - 40
    x = x0 + c - _probe(build(x0), lands)
    d = build(x)
    assert _probe(d, host_w) == _probe(d, lands) == c, "calibration: landing and host start not aligned"

    def ok(trace):
        ctl = decoded(trace, d, "ctl")[0]
        assert ctl == 0x11, f"LRT0.CTL {ctl:#04x}, want RUN with FIRED = 001 (0x11)"
        errsum_zero(trace, d)
        return {"lrt0_ctl": hex(ctl), "race_cycle": c, "p1_rise_cycle": x}

    d.checks.append(ok)
    d.model_checks.append(lambda model, trace: {"t0_after": model.lines[0].T[0],
                                                "cw_writes": len([e for e in model.trace if e[1] == 0])})
    return d


def audit_mod2_zero_wrap():
    """MAJOR 2: MOD2 = 0, PH = PRE = 0xFFFF, INC = 1: the first advance wraps PH to 0 (16 bits), so the next symbol
    (bit 0 = 0, MOD = 8) holds for a full period of 8. S0 bits 1, 0, 1, 0, ... drive O1."""
    d = Demo("v5_audit_mod2_zero_wrap_65536")
    d.stream(0, False, TX_BASE, bytes([0x55]))
    d.out(1, 0, A0)                                                      # O1 = COMMITTED bit 0
    d.line(0, mod=8, mod2=0, pre=0xFFFF, v5=vt.v5_byte(mod2_sel=1, ser=vt.SER_TX))
    d.arm(0)
    d.start()
    d.idle(200)
    d.finish([("srt0", srt_addr(0), 2), ("ph0", vt.lrt_addr(0, 0), 2)])
    d.wires = {"o1": 1}

    def ok(trace):
        wire = pad(trace, 1, d.marks["start"], d.marks["end"])
        r = runs(wire[wire.index(1):])
        # bit 1 (MOD2 = 0) for one cycle, bit 0 (MOD = 8) for a full period from PH = 0, and so on
        assert r[:7] == [(1, 1), (0, 8), (1, 1), (0, 7), (1, 1), (0, 7), (1, 1)], f"O1 runs {r[:8]}"
        srt = decoded(trace, d, "srt0")
        assert srt[0] == 1 and not srt[1] & 0x80, f"SRT0 {bytes(srt).hex()}"
        errsum_zero(trace, d)
        return {"o1_runs": r[:7], "srt0": bytes(srt).hex()}

    d.checks.append(ok)
    return d


def audit_frozen_follow_sc_clear():
    """MINOR 3: SC = 1 (accepted edge, FOLLOW = 0); frozen, FOLLOW := 1 then 0 again; md2_line.v clears SC in
    every cycle with FOLLOW = 1, frozen or not, so the first wrap after the freeze gives SYNC = SC = 0."""
    d = Demo("v5_audit_frozen_follow_sc_clear")
    edge = vt.edge_byte(0, 1)
    d.line(0, mod=4000, edge=edge)
    d.arm(0, 0b110)                                                      # ARM + REN
    d.start()
    d.idle(20)
    d.drive(P0, 0)
    d.idle(4)
    d.drive(P0, 1)                                                       # accepted: SC := 1, PH := 0
    d.idle(10)
    d.read("ctl_before", vt.lrt_addr(0, vt.LRT_CTL), 1)
    d.w(DBG_BASE, [1])                                                   # FREEZE
    d.w(vt.line_addr(0, 0x10), [edge | 0x80])                            # FOLLOW := 1 (frozen)
    d.idle(8)
    d.w(vt.line_addr(0, 0x10), [edge])                                   # FOLLOW := 0 (frozen)
    d.idle(8)
    d.w(DBG_BASE, [0])                                                   # resume
    d.idle(4000)                                                         # one wrap: SYNC := SC
    d.finish([("ctl_after", vt.lrt_addr(0, vt.LRT_CTL), 1)])
    d.expect_faults = {"contract": 2}                                    # both LINE writes while RUN, on purpose

    def ok(trace):
        before, after = decoded(trace, d, "ctl_before")[0], decoded(trace, d, "ctl_after")[0]
        assert before & 0x0F == 0x05, f"LRT0.CTL before {before:#04x} (RUN, REN, SYNC 0)"
        assert after & 0x0F == 0x05, f"LRT0.CTL after {after:#04x}: SYNC took a stale SC"
        errsum_zero(trace, d)
        return {"ctl_before": hex(before), "ctl_after": hex(after)}

    d.checks.append(ok)
    d.model_checks.append(lambda model, trace: {"sc": model.lines[0].SC, "sp": model.lines[0].SP})
    return d


def audit_frozen_replay_rewind_nv_clear():
    """MINOR 4: S0 in replay holds two records (WV, NV); a host rewind while frozen clears NV (md2_stream.v), so
    after the resume S0 refetches both records (POS = 8), not one (POS = 4 with a stale NV)."""
    d = Demo("v5_audit_frozen_replay_rewind_nv_clear")
    far = 0x40000                                                        # intervals never reached
    words = [(far << 13) | v for v in (1, 2, 3, 4)]
    d.w(DATA + 0x80, b"".join(w.to_bytes(4, "little") for w in words))
    d.w(stream_addr(0), [1, 0x80, 0, 16, 0, 0, 0])
    d.w(srt_addr(0) + 2, [1])
    d.w(DBG_BASE + 8, [1, 0])                                            # EMASK = P0
    d.w(DBG_BASE + 2, [2])                                               # ECTL: RPL
    d.idle(40)
    d.mark("start")
    d.read("srt_before", srt_addr(0), 2)
    d.w(DBG_BASE, [1])                                                   # FREEZE
    d.w(srt_addr(0) + 2, [1])                                            # rewind while frozen
    d.w(DBG_BASE, [0])
    d.idle(40)
    d.finish([("srt_after", srt_addr(0), 2), ("dbg", DBG_BASE, 0x14)])

    def ok(trace):
        before, after = decoded(trace, d, "srt_before"), decoded(trace, d, "srt_after")
        assert before[:2] == [8, 0] and after[:2] == [8, 0], f"SRT0 POS before {before}, after {after}"
        errsum_zero(trace, d)
        return {"srt_before": bytes(before).hex(), "srt_after": bytes(after).hex()}

    d.checks.append(ok)
    d.model_checks.append(lambda model, trace: {"wv_nv": (model.mem.streams[0].WV, model.mem.streams[0].NV)})
    return d


AUDIT = {
    "cfg_pipe_host_start_race": audit_cfg_pipe_host_start_race,
    "mod2_zero_wrap_65536": audit_mod2_zero_wrap,
    "frozen_follow_sc_clear": audit_frozen_follow_sc_clear,
    "frozen_replay_rewind_nv_clear": audit_frozen_replay_rewind_nv_clear,
}


@pytest.mark.parametrize("name", list(AUDIT))
def test_v5_audit_model(name):
    _model(name, AUDIT[name]())


@ICARUS
@pytest.mark.parametrize("name", list(AUDIT))
def test_v5_rtl_audit(name):
    _rtl(name, AUDIT[name]())
