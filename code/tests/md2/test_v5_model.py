"""v5 additions in the metronome2 cycle model (BOTS/PLANS/V5_PLAN_20261207.md, D52-D55; model only, RTL pending):
TMMASK, MOD2, direct stream TX/RX/duplex and the loadable line-coding tables LCT0/LCT1.

Every protocol test runs with no core program loaded: after configuration the lines move every bit between the
pins and the streams on their own (zero core moves). Bit-level checks read the committed symbol at each commit
and the received bytes in the data RAM. `test_v4_equivalence_*` runs lockstep scenarios on this model and on the
v4 model from git (b73d84f) and requires identical pins and state with every v5 bit at 0.

    python -m pytest code/tests/md2/test_v5_model.py -q
"""
from __future__ import annotations

import importlib
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / "sim/reference")]

from metronome2 import Chip, m, spi  # noqa: E402

IDLE = spi.IDLE
HM, HS = m.HOST_MAP, m.HOST_STRIDE
LINE = lambda l, off: HM["LINE_BASE"] + HS["LINE"] * l + off      # noqa: E731
LRT = lambda l, off: HM["LRT_BASE"] + HS["LRT"] * l + off         # noqa: E731
STREAM = lambda k: HM["STREAM_BASE"] + HS["STREAM"] * k            # noqa: E731
SRT = lambda k: HM["SRT_BASE"] + HS["SRT"] * k                     # noqa: E731
LCT = lambda k: HM["LCT_BASE"] + HS["LCT"] * k                     # noqa: E731
OUT = lambda o: HM["OUT_BASE"] + HS["OUT"] * o                     # noqa: E731
RX_BASE = 0x400


# ------------------------------------------------------------------------------------------------- LCT tables
def ent(nxt, out0=0, out1=0, hold=0, qop=0):
    """TX entry: q_op 0 q:=out0, 1 q^=out0, 2 q:=tx_bit, 3 q:=~q."""
    return nxt | out0 << 3 | out1 << 4 | hold << 5 | qop << 6


def rent(nxt, out0=0, hold=0, raw=0, err=0):
    """RX entry: push out0 (or the raw bit) unless hold; err sets LCTERR."""
    return nxt | out0 << 3 | hold << 5 | raw << 6 | err << 7


def table(fn):
    return bytes(fn(st, d) for st in range(8) for d in range(2))


# USB full-speed: NRZI (0 = transition) with a stuffed 0 after six 1s. TX plain input, RX differential input.
USB_TX = table(lambda st, d: ent(0, out0=1, hold=1, qop=1) if st >= 6 else
               (ent(st + 1, out0=0, qop=1) if d else ent(0, out0=1, qop=1)))
USB_TX_NOSTUFF = table(lambda st, d: ent(0, out0=1 - d, qop=1))
USB_RX = table(lambda st, d: (rent(0, hold=1, err=1) if d else rent(0, hold=1)) if st >= 6 else
               (rent(st + 1, out0=1) if d else rent(0, out0=0)))
# CAN: a complementary stuff bit after five equal bits; stuff bits count in the next run. Diff-in both ways.
CAN_TX = table(lambda st, d: ent(1, qop=2) if st == 0 else (ent(1, hold=1, qop=3) if st >= 5 else
               (ent(st + 1, qop=2) if d else ent(1, qop=2))))
CAN_RX = table(lambda st, d: rent(1, raw=1) if st == 0 else
               ((rent(1, hold=1, err=1) if d else rent(1, hold=1)) if st >= 5 else
                (rent(st + 1, raw=1) if d else rent(1, raw=1))))
# HDLC: a stuffed 0 after five 1s. Plain input both ways.
HDLC_TX = table(lambda st, d: ent(0, out0=0, hold=1, qop=0) if st >= 5 else
                (ent(st + 1, qop=2) if d else ent(0, qop=2)))
HDLC_RX = table(lambda st, d: ((rent(0, hold=1, err=1) if d else rent(0, hold=1)) if st >= 5 else
                               (rent(st + 1, raw=1) if d else rent(0, raw=1))))
# Biphase mark: a transition at every bit start, another mid-bit for a 1. One beat per half bit: state 0 takes the
# bit and remembers it in the state (2 + d); states 2 and 3 emit the second half without consuming.
BMC_TX = table(lambda st, d: ent(2 + d, qop=3) if st == 0 else
               (ent(0, out0=st & 1, hold=1, qop=1) if st in (2, 3) else ent(0)))


def lsb_bits(data):
    return [(b >> i) & 1 for b in data for i in range(8)]


def usb_wire(bits, q=0):
    """Reference NRZI + bit stuffing (with the trailing stuff after a final run of six)."""
    out, run = [], 0
    for b in bits:
        if b:
            run += 1
        else:
            q ^= 1
            run = 0
        out.append(q)
        if run == 6:
            q ^= 1
            out.append(q)
            run = 0
    return out


def stuff_wire(bits, n, complement_equal):
    """HDLC (n=5 ones, stuff 0) or CAN (n=5 equal bits, stuff complement)."""
    out, run, last = [], 0, None
    for b in bits:
        out.append(b)
        if complement_equal:
            run = run + 1 if b == last else 1
            last = b
        else:
            run = run + 1 if b else 0
        if run == n:
            s = (1 - b) if complement_equal else 0
            out.append(s)
            run, last = (1, s) if complement_equal else (0, None)
    return out


def bmc_wire(bits, q=0):
    out = []
    for b in bits:
        q ^= 1
        out.append(q)
        q ^= b
        out.append(q)
    return out


# ------------------------------------------------------------------------------------------------- harness
class Bench:
    def __init__(self):
        self.ch = Chip()
        self.uio = 0
        self.loop = 0            # uio bits fed back from uio_out (pin loopback)
        self.commits = {l: [] for l in range(m.N_LINES)}
        self.steps(4)

    def w(self, addr, data):
        self.ch.backdoor_write(addr, bytes(data))

    def steps(self, n, uio=None):
        for _ in range(n):
            if uio is not None:
                self.uio = uio
            out = self.ch.step(IDLE, self.uio)
            self.uio = (self.uio & ~self.loop) | (out[1] & self.loop)
            for l, ln in enumerate(self.ch.lines):
                if ln.beat or (ln.RUN and not ln.run_t):
                    self.commits[l].append(ln.COMMITTED)

    def line(self, l, inc=1, mod=8, t0=0xFFFF, t1=0xFFFF, t2=0xFFFF, pre=0, edge=0x10, t0edge=0, pins=0, snap=3,
             lut0=0, mod2=0, v5=0, follow=0, ren=0):
        cfg = bytearray(0x20)
        for off, v in ((0, inc), (2, mod), (4, t0), (6, t1), (8, t2), (0xA, pre), (0xC, 0), (0xE, 0xFFFF),
                       (0x1D, mod2)):
            cfg[off:off + 2] = v.to_bytes(2, "little")
        cfg[0x10] = edge | follow << 7
        cfg[0x11], cfg[0x12], cfg[0x13] = t0edge, pins, snap
        cfg[0x14:0x18] = lut0.to_bytes(4, "little")
        cfg[0x1F] = v5
        self.w(LINE(l, 0), cfg)
        self.w(LRT(l, 2), [0x02 | ren << 2])                           # ARM (and REN)

    def stream(self, k, mode, start, data=b"", length=None):
        if mode == 0:
            self.w(HM["DATA_BASE"] + start, data)
        n = len(data) if length is None else length
        self.w(STREAM(k), [mode, start & 0xFF, start >> 8, n & 0xFF, n >> 8, 0, 0])
        self.w(SRT(k) + 2, [1])                                          # rewind

    def go(self, n):
        """Start every armed line with a rise on P0 (uio[0]), then run n cycles."""
        self.steps(8)                                                    # streams prefetch
        self.steps(2, uio=self.uio & ~1)
        self.uio |= 1
        self.steps(n)

    def rx_bytes(self, n, base=RX_BASE):
        return bytes(self.ch.mem.data[base:base + n])


def v5(mod2_sel=0, ser=0, str_sel=0, lct_en=0, lct_mode=0):
    return mod2_sel | ser << 2 | str_sel << 4 | lct_en << 5 | lct_mode << 6


A0_LUT = 0xAAAAAAAA            # LUT0[{REM, B1, A2, A1, A0}] = A0


def tx_rx_bench(data, tx_table=None, rx_table=None, tx_mode=0, rx_mode=2, mod=8, rx_len=None):
    """Line 0 transmits S0 on pin O1 (uio[1]); line 1 samples P1 at tap 0 and receives into S1. Both start on the
    same P0 rise; O1 loops back to P1."""
    b = Bench()
    b.loop = 0x02
    b.stream(0, 0, 0x100, data)
    b.stream(1, 1, RX_BASE, length=len(data) if rx_len is None else rx_len)
    if tx_table is not None:
        b.w(LCT(0), tx_table)
    if rx_table is not None:
        b.w(LCT(1), rx_table)
    b.w(OUT(1), [0x04 | 0, 0x00, 0, 0] + list(A0_LUT.to_bytes(4, "little")) + [0xFF] * 4)   # O1 = L0 bit 0
    b.line(0, mod=mod, v5=v5(ser=1, str_sel=0, lct_en=tx_table is not None, lct_mode=tx_mode))
    b.line(1, mod=mod, t0=mod - 2, pins=0x01, snap=0, lut0=A0_LUT,
           v5=v5(ser=2, str_sel=1, lct_en=rx_table is not None, lct_mode=rx_mode))
    return b


# ------------------------------------------------------------------------------------------------- V4 TMMASK
@pytest.mark.parametrize("mask", [0, 1])
def test_tmmask_suppresses_tapmiss(mask):
    b = Bench()
    # follower: beat on every accepted P0 rise; tap 0 at phase 50 is never reached before the second edge
    b.line(0, mod=100, t0=50, follow=1, ren=1, t0edge=mask << 7)
    b.go(10)
    b.steps(2, uio=0)
    b.steps(6, uio=1)
    ln = b.ch.lines[0]
    assert ln.TMMASK == mask
    assert ln.TAPMISS == (0 if mask else 1)
    assert b.ch.backdoor_read(LRT(0, 5)) & 1 == ln.TAPMISS
    from metronome2 import regs
    assert (regs.errsum(b.ch) >> 2) & 1 == ln.TAPMISS


# ------------------------------------------------------------------------------------------------- V3 MOD2
def beat_gaps(b, l, n):
    cyc = []
    for _ in range(n):
        b.steps(1)
        if b.ch.lines[l].beat:
            cyc.append(b.ch.cycle)
    return [y - x for x, y in zip(cyc, cyc[1:])]


def test_mod2_follows_tx_bit0():
    data = bytes([0b10110010, 0x0F])
    b = Bench()
    b.stream(0, 0, 0x100, data)
    b.line(0, mod=4, mod2=7, v5=v5(mod2_sel=1, ser=1))
    b.go(0)
    gaps = beat_gaps(b, 0, 120)
    bits = lsb_bits(data)
    # the period after a commit is MOD2 when the committed bit 0 is 1; commit i carries bit i
    want = [7 if x else 4 for x in bits[1:]]                # gap j follows the commit of bit j + 1
    assert gaps[:15] == want[:15]


@pytest.mark.parametrize("sel,bit", [(1, 0), (2, 1), (3, 3)])
def test_mod2_select_bits(sel, bit):
    b = Bench()
    b.line(0, mod=4, mod2=9, v5=v5(mod2_sel=sel))
    ln = b.ch.lines[0]
    for sym in range(16):
        assert ln.mod_for_sym(sym) == (9 if (sym >> bit) & 1 else 4)
    ln.STAGED = 1 << bit                      # as if staged by L.SYM before the start
    b.go(4)
    assert ln.RUN and ln.COMMITTED == 1 << bit
    assert beat_gaps(b, 0, 40)[:3] == [9, 9, 9]


@pytest.mark.parametrize("staged,fired", [(0, 0b000), (1, 0b010)])
def test_mod2_fired_at_start(staged, fired):
    """FIRED on a start is judged against the modulus of the symbol the start commits."""
    b = Bench()
    b.line(0, mod=4, mod2=8, t1=5, pre=6, v5=v5(mod2_sel=1))
    b.ch.lines[0].STAGED = staged
    b.steps(2, uio=0)
    b.steps(1, uio=1)
    while not b.ch.lines[0].RUN:
        b.steps(1)
    assert b.ch.lines[0].FIRED == fired


def test_mod2_sel_zero_is_v4():
    b = Bench()
    b.line(0, mod=5, mod2=11, v5=0)
    b.ch.lines[0].STAGED = 0xF
    b.go(0)
    assert beat_gaps(b, 0, 40)[:4] == [5, 5, 5, 5]


# ------------------------------------------------------------------------------------------------- V1 direct TX/RX
def test_direct_tx_commits_stream_bits():
    data = bytes([0xA5, 0x3C, 0x01])
    b = Bench()
    b.stream(0, 0, 0x100, data)
    b.line(0, mod=6, v5=v5(ser=1))
    b.go(6 * 30)
    got = [c & 1 for c in b.commits[0]]
    assert got[:24] == lsb_bits(data)
    assert all(c == 0 for c in got[24:])                       # after END the line commits STAGED again
    s = b.ch.mem.streams[0]
    assert s.END and not s.STARVED and b.ch.trace == []


def test_direct_tx_msb_first_on_s1():
    data = bytes([0x81, 0x40])
    b = Bench()
    b.w(HM["DATA_BASE"] + 0x200, data)
    b.w(STREAM(1), [0x02, 0x00, 0x02, 2, 0, 0, 0])               # TX, MSB first, START 0x200
    b.w(SRT(1) + 2, [1])
    b.line(0, mod=5, v5=v5(ser=1, str_sel=1))
    b.go(5 * 20)
    want = [(x >> (7 - i)) & 1 for x in data for i in range(8)]
    assert [c & 1 for c in b.commits[0][:16]] == want


@pytest.mark.parametrize("mod", [6, 8, 13])          # pin loopback latency: sample tap mod-2 >= 4
def test_direct_tx_rx_loopback(mod):
    data = bytes([0x5A, 0xFF, 0x00, 0xC3, 0x7E])
    b = tx_rx_bench(data, mod=mod)
    b.go(mod * (len(data) * 8 + 6))
    assert b.rx_bytes(len(data)) == data
    assert b.ch.mem.streams[1].END and not any(s.STARVED for s in b.ch.mem.streams)
    assert b.ch.trace == []


def test_direct_duplex_two_lines():
    """Duplex on one line: TX from S0 (STR_SEL) and RX into S1 (~STR_SEL), sampling its own pin via loopback."""
    data = bytes([0x12, 0x34])
    b = Bench()
    b.loop = 0x02
    b.stream(0, 0, 0x100, data)
    b.stream(1, 1, RX_BASE, length=len(data))
    b.w(OUT(1), [0x04, 0x00, 0, 0] + list(A0_LUT.to_bytes(4, "little")) + [0xFF] * 4)
    # line 0 transmits S0 and, sampling its own pin through the loopback, receives into S1 (STR_SEL ^ 1)
    b.line(0, mod=8, t0=6, pins=0x01, snap=0, lut0=A0_LUT, v5=v5(ser=3, str_sel=0))
    b.go(8 * 22)
    assert b.rx_bytes(2) == data


def test_rx_lowest_line_wins():
    b = Bench()
    b.stream(1, 1, RX_BASE, length=1)
    for l in (0, 1):
        b.line(l, mod=4, t0=1, pins=0x00, snap=0, lut0=A0_LUT if l == 0 else 0x55555555, v5=v5(ser=2, str_sel=1))
    b.go(4 * 10)
    # line 0 samples P0 = 1 -> pushes 1s; line 1's table would push 0s
    assert b.rx_bytes(1) == b"\xff"


# ------------------------------------------------------------------------------------------------- V2 LCT
def test_lct_usb_nrzi_stuffing_and_trailing_stuff():
    data = bytes([0xFF, 0x01, 0xFC])          # a long run of ones and a final run of six (trailing stuff)
    b = tx_rx_bench(data, tx_table=USB_TX, rx_table=USB_RX, tx_mode=0, rx_mode=3)
    b.go(8 * 40)
    wire = usb_wire(lsb_bits(data))
    got = [c & 1 for c in b.commits[0]]
    assert got[:len(wire)] == wire
    assert len(wire) > 24 and wire[-1] != wire[-2]          # stuffs happened, the last one after S.END
    assert b.rx_bytes(len(data)) == data
    assert b.ch.lines[1].LCTERR == 0 and not any(s.STARVED for s in b.ch.mem.streams)
    assert b.ch.trace == []


def test_lct_usb_rx_seven_ones_sets_lcterr_w1c():
    data = bytes([0xFF, 0xFF])
    b = tx_rx_bench(data, tx_table=USB_TX_NOSTUFF, rx_table=USB_RX, tx_mode=0, rx_mode=3)
    b.go(8 * 22)
    ln = b.ch.lines[1]
    assert ln.LCTERR == 1
    assert b.ch.backdoor_read(LRT(1, 5)) == 0b10
    from metronome2 import regs
    assert (regs.errsum(b.ch) >> 2) & 1 == 0                   # LCTERR is not in ERRSUM
    b.w(LRT(1, 5), [0x01])                                       # W1C of TAPMISS only
    assert ln.LCTERR == 1
    b.w(LRT(1, 5), [0x02])
    assert ln.LCTERR == 0 and b.ch.backdoor_read(LRT(1, 5)) == 0


def test_lct_can_stuffing_chained():
    bits = [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0]
    data = bytes(sum(bits[8 * i + j] << j for j in range(8)) for i in range(3))
    b = tx_rx_bench(data, tx_table=CAN_TX, rx_table=CAN_RX, tx_mode=1, rx_mode=3)
    b.go(8 * 34)
    wire = stuff_wire(bits, 5, complement_equal=True)
    assert wire[:11] == [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0]       # 00000 -> 1 -> 1111 -> 0
    assert [c & 1 for c in b.commits[0]][:len(wire)] == wire
    assert b.rx_bytes(3) == data and b.ch.lines[1].LCTERR == 0


def test_lct_can_rx_six_equal_is_error():
    data = bytes([0x00, 0x00])
    b = tx_rx_bench(data, tx_table=None, rx_table=CAN_RX, rx_mode=3)       # plain TX: no stuffing
    b.go(8 * 20)
    assert b.ch.lines[1].LCTERR == 1


def test_lct_hdlc_stuffing():
    data = bytes([0xFF, 0x3E, 0x7C, 0xF8])
    b = tx_rx_bench(data, tx_table=HDLC_TX, rx_table=HDLC_RX, tx_mode=0, rx_mode=2)
    b.go(8 * 44)
    wire = stuff_wire(lsb_bits(data), 5, complement_equal=False)
    assert [c & 1 for c in b.commits[0]][:len(wire)] == wire
    assert b.rx_bytes(4) == data and b.ch.lines[1].LCTERR == 0


def test_lct_bmc_tx():
    data = bytes([0xB2, 0x0F])
    b = Bench()
    b.stream(0, 0, 0x100, data)
    b.w(LCT(0), BMC_TX)
    b.line(0, mod=4, v5=v5(ser=1, lct_en=1, lct_mode=0))
    b.go(4 * 40)
    wire = bmc_wire(lsb_bits(data))
    got = [c & 1 for c in b.commits[0]]
    assert got[:32] == wire
    assert all(c == 0 for c in got[32:])                       # after the last half bit: STAGED (0) again
    assert not b.ch.mem.streams[0].STARVED


def test_lct_out1_drives_symbol_bit1():
    """out1 lands in COMMITTED bit 1 (e.g. USB SE0 or a driver enable); bits 3:2 keep STAGED."""
    tab = table(lambda st, d: ent(0, out1=d ^ 1, qop=2))
    b = Bench()
    b.stream(0, 0, 0x100, b"\x0F")
    b.w(LCT(0), tab)
    b.line(0, mod=4, v5=v5(ser=1, lct_en=1))
    b.ch.lines[0].STAGED = 0b1100
    b.go(4 * 12)
    got = b.commits[0][:8]
    assert got == [0b1100 | ((x ^ 1) << 1) | x for x in lsb_bits(b"\x0F")]


def test_lct_ignored_on_lines_2_3():
    data = bytes([0xFF])
    b = Bench()
    b.stream(0, 0, 0x100, data)
    b.line(2, mod=4, v5=v5(ser=1, lct_en=1))
    b.go(4 * 12)
    assert [c & 1 for c in b.commits[2]][:8] == lsb_bits(data)


def test_lct_config_block_and_inventory():
    assert m.CONFIG_BITS_TOTAL == 2468 and m.CONFIG_BITS["lct"] == 256 and m.CONFIG_BITS["line"] == 1000
    b = Bench()
    b.w(LCT(1) + 3, [0xA7])
    assert b.ch.lct[1].TAB[3] == 0xA7 and b.ch.backdoor_read(LCT(1) + 3) == 0
    assert HM["LCT_BASE"] == HM["STREAM_BASE"] + HS["STREAM"] * m.N_STREAMS
    assert HM["LCT_BASE"] + HS["LCT"] * m.N_LCT == HM["OUT_BASE"]


# ------------------------------------------------------------------------------------------------- v4 equivalence
EQ_SCENARIOS = ["smoke", "follower", "hold", "random_1", "v3_freeze2", "v4_config_write"]


@pytest.fixture(scope="module")
def v4_model(tmp_path_factory):
    if shutil.which("git") is None:
        pytest.skip("needs git")
    d = tmp_path_factory.mktemp("v4ref")
    pkg = d / "metronome2_v4"
    pkg.mkdir()
    rev = "b73d84f"
    try:
        for f in ("__init__", "asm", "chip", "core", "host", "line", "memory", "regs", "spi", "units"):
            src = subprocess.run(["git", "show", f"{rev}:sim/reference/metronome2/{f}.py"], cwd=ROOT,
                                 capture_output=True, check=True).stdout
            (pkg / f"{f}.py").write_bytes(src)
        (d / "machine_v4.py").write_bytes(subprocess.run(["git", "show", f"{rev}:code/md2/machine.py"], cwd=ROOT,
                                                         capture_output=True, check=True).stdout)
    except subprocess.CalledProcessError:
        pytest.skip(f"v4 baseline {rev} not in this checkout")
    (pkg / "md.py").write_text(
        "import importlib.util, sys\nfrom pathlib import Path\n"
        "_P = Path(__file__).resolve().parents[1] / 'machine_v4.py'\n"
        "if 'md2_machine_v4' in sys.modules:\n    m = sys.modules['md2_machine_v4']\nelse:\n"
        "    _s = importlib.util.spec_from_file_location('md2_machine_v4', _P)\n"
        "    m = importlib.util.module_from_spec(_s)\n    sys.modules['md2_machine_v4'] = m\n"
        "    _s.loader.exec_module(m)\n", encoding="utf-8")
    sys.path.insert(0, str(d))
    sys.path.insert(0, str(ROOT / "code/tests/lockstep_v2"))
    return importlib.import_module("metronome2_v4.chip").Chip


@pytest.mark.parametrize("name", EQ_SCENARIOS)
def test_v4_equivalence(v4_model, name):
    import scenarios
    sc = scenarios.build(name)
    a, b = Chip(), v4_model()
    oa = (0, 0, 0)
    for t, (ui, hi, uio, rst) in enumerate(sc.steps):
        u = uio(t, oa) if callable(uio) else uio
        h = hi(t, oa) if callable(hi) else hi
        ui2 = (ui & 7) | (h & 0xF8)
        oa = tuple(a.step(ui2, u & 0xFF, rst))
        assert oa == tuple(b.step(ui2, u & 0xFF, rst)), f"{name}: cycle {t}"
    st = lambda c: ([(l.PH, l.RUN, l.STAGED, l.COMMITTED, l.FIRED, l.TAPMISS, l.SN, l.REM) for l in c.lines],  # noqa
                    [(s.POS, s.BIDX, s.STARVED) for s in c.mem.streams], bytes(c.mem.data), c.MISR)
    assert st(a) == st(b)


# ------------------------------------------------------------------------------------------------- audit fixes (Delegate 3C)
# Four model/RTL edge-case divergences found by the v5 audit; the same counterexamples are replayed on the RTL by
# code/tests/lockstep_v2/test_v5_features.py::test_v5_rtl_audit_*.
DBG = HM["DBG_BASE"]


def spi_write(b, addr, data, at_write=None):
    """Host write over the SPI link (SCK = clk/4). at_write(ch) runs just before the cycle that applies a byte."""
    for f in spi.write_frames(addr, bytes(data), 2):
        if at_write is not None and b.ch.host.WR is not None:
            at_write(b.ch)
        b.ch.step(f, b.uio)


def test_audit_cfg_pipe_host_start_race():
    """MAJOR 1: a configuration byte landing at the end of the cycle of a host LRT.CTL start must not be seen by
    the start (md2_cfg_cells change on the clock edge): FIRED is judged against the cycle-t T0."""
    b = Bench()
    b.line(0, inc=0, mod=8, t0=0)                       # T0 = 0 <= PH = 0: tap 0 counts as fired at the start
    b.w(LRT(0, 2), [0])                                 # disarm: the host start below is the only start
    b.steps(4)
    t0 = LINE(0, 0x04)

    def land(ch):                                       # T0 := 5, landing in the same cycle as the start
        ch.cfg_pipe.append((t0, 5))

    spi_write(b, LRT(0, 2), [0x01], at_write=land)      # RUN
    ln = b.ch.lines[0]
    assert ln.T[0] == 5 and ln.RUN
    assert ln.FIRED == 0b001, "the start saw the configuration landing in its own cycle"


def test_audit_cfg_pipe_host_phase_start_race():
    """MAJOR 1 (PHASE variant): an edge start and a host PHASE write in the same cycle; the start's FIRED is
    re-judged at the written phase against the cycle-t taps, not the T1 byte landing in that cycle."""
    b = Bench()
    b.line(0, inc=0, mod=8, t1=3)                       # armed, EDGE = P0 rise
    b.steps(4)
    ln = b.ch.lines[0]

    def edge_and_land(ch):
        ch.s2, ch.sp = ch.s2 | 1, ch.sp & ~1            # synchronised P0 rise in this cycle: the line starts
        ch.cfg_pipe.append((LINE(0, 0x06), 7))          # T1 := 7 lands at the end of the same cycle

    spi_write(b, LRT(0, 0), [4], at_write=edge_and_land)
    assert ln.RUN and ln.PH == 4 and ln.T[1] == 7
    assert ln.FIRED == 0b010, "T1 = 3 <= PH = 4 at the start (cycle-t configuration)"


def test_audit_mod2_zero_wrap_is_16_bit():
    """MAJOR 2: MOD2 = 0 with PH = 0xFFFF, INC = 1: PH wraps to 0 (md2_line.v nx[15:0]), not 0x10000; the next
    symbol (bit 0 = 0, MOD = 8) then waits a full period instead of beating at once."""
    b = Bench()
    b.stream(0, 0, 0x100, bytes([0x01, 0x00]))          # bits 1, 0, 0, ...
    b.line(0, mod=8, mod2=0, pre=0xFFFF, v5=v5(mod2_sel=1, ser=1))
    b.go(0)
    ln = b.ch.lines[0]
    while not ln.RUN:
        b.steps(1)
    assert ln.PH == 0xFFFF and ln.COMMITTED & 1 and ln.eff_mod == 0
    seen, beats = [], []
    for _ in range(30):
        b.steps(1)
        seen.append(ln.PH)
        if ln.beat:
            beats.append(b.ch.cycle)
    assert max(seen) <= 0xFFFF
    assert seen[0] == 0 and ln.eff_mod == 8
    assert [y - x for x, y in zip(beats, beats[1:])][:2] == [8, 8]


def freeze(b, on):
    spi_write(b, DBG, [int(on)])


def test_audit_frozen_follow_clears_sc():
    """MINOR 3: md2_line.v clears SC whenever FOLLOW = 1, frozen or not."""
    b = Bench()
    b.line(0, mod=2000, ren=1)                          # non-follower, REN: an accepted edge sets SC
    b.go(10)
    b.steps(2, uio=0)
    b.steps(4, uio=1)                                   # accept
    ln = b.ch.lines[0]
    assert ln.RUN and ln.SC == 1 and ln.SP == 0
    freeze(b, 1)
    assert b.ch.FRZ
    edge = b.ch.lines[0].cfg[0x10]
    spi_write(b, LINE(0, 0x10), [edge | 0x80])          # FOLLOW := 1 while frozen (lands two cycles later)
    b.steps(4)
    assert ln.FOLLOW == 1 and ln.SC == 0
    spi_write(b, LINE(0, 0x10), [edge])                 # FOLLOW := 0, still frozen
    b.steps(4)
    freeze(b, 0)
    assert not b.ch.FRZ and ln.FOLLOW == 0
    while not ln.beat:
        b.steps(1)
    assert ln.SP == 0, "SP took the stale SC at the first wrap after the freeze"


def replay_bench():
    b = Bench()
    far = 0x40000                                       # intervals never reached: records stay buffered
    words = [(far << 13) | 1, (far << 13) | 2, (far << 13) | 3, (far << 13) | 4]
    b.w(HM["DATA_BASE"] + 0x80, b"".join(w.to_bytes(4, "little") for w in words))
    b.w(STREAM(0), [1, 0x80, 0, 16, 0, 0, 0])
    b.w(SRT(0) + 2, [1])
    b.w(DBG + 8, [1, 0])                                # EMASK = P0
    b.w(DBG + 2, [2])                                   # ECTL: RPL
    b.steps(20)
    return b


def test_audit_frozen_replay_rewind_clears_nv():
    """MINOR 4: md2_stream.v clears NV on every rewind, including a host rewind while frozen."""
    b = replay_bench()
    s = b.ch.mem.streams[0]
    assert s.WV and s.NV and s.POS == 8
    freeze(b, 1)
    spi_write(b, SRT(0) + 2, [1])                       # rewind while frozen
    assert s.POS == 0 and not s.WV and not s.NV
    freeze(b, 0)
    b.steps(20)
    assert s.WV and s.NV and s.POS == 8 and s.WB & 0x1FFF == 1 and s.NB & 0x1FFF == 2


def test_audit_unfrozen_normal_rewind_clears_nv():
    """Same rule outside replay: a rewind with RPL = 0 also clears a stale NV before replay is re-enabled."""
    b = replay_bench()
    s = b.ch.mem.streams[0]
    spi_write(b, DBG + 2, [0])                          # RPL := 0 (NV stays 1)
    assert s.NV
    spi_write(b, SRT(0) + 2, [1])
    assert not s.NV
