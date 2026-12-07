"""Generated-clock, fixed-frame half-duplex scores on one shared open-drain wire.

A single thread runs at the receive tap. It reads the current beat's snapshot
and stages the next beat in the same burst, including across a switch on the
last received bit. The static checker bounds that path to the next boundary.
"""
from __future__ import annotations

from itertools import groupby

from score.ast import CrcDecl, Num
from score.model import DATA_SYMBOL, inst_name

from .bus import RX_CAP, _lut_slot
from .ctx import RX_BASE, TX_BASE, emit_out_pins, emit_threads
from .emit import imm
from .flatten import crc_range, field_bits, frame_shape, gap_beats
from .plan import (CompileError, RxPlan, expected_level, explicit_samples, intervals_for, plan_taps, plan_tx,
                   seg_levels, wire_idle)
from .tx import TxGen, _rev


def _unsupported(message):
    raise CompileError("E-UNSUPPORTED", f"generated shared-wire template: {message}")


def _blocks(steps):
    yield steps
    for s in steps:
        if s.kind == "switch":
            for _, arm in s.cases:
                yield from _blocks(arm)
            yield from _blocks(s.body)


def _bits(value, width, order):
    positions = range(width - 1, -1, -1) if order == "msb" else range(width)
    return [(value >> i) & 1 for i in positions]


class SharedGen(TxGen):
    def __init__(self, x, wire):
        super().__init__(x)
        self.wire = wire
        self.sample = next(t for t in x.taps if f"sample {wire}" in t.why)
        self.selectors = {}
        self.tx_fields = []
        self.rx_fields = []
        self.checks = {}
        self.starts = {}
        self.feeds = set()
        self.poly = None
        blocks = list(_blocks(x.frame))
        for block in blocks:
            for s in block:
                if s.kind == "switch" and s.name not in self.selectors:
                    if len(self.selectors) == 4:
                        _unsupported("at most four named switch selectors fit in the scratch registers")
                    self.selectors[s.name] = f"R{len(self.selectors)}"
                if s.kind == "field" and s.f.type.kind in ("parity", "crc"):
                    self.checksum_plan(block, s.f)

    def checksum_plan(self, block, f):
        t = f.type
        if t.kind == "parity":
            lsb = not self.x.msb
            d = CrcDecl(t.parity, 1, 1, 0, lsb, lsb, int(t.parity == "odd"))
        else:
            d = self.x.crc_decl(t.crc)
            if (t.order or self.x.order) != self.x.order or d.refin != d.refout or d.refin != (not self.x.msb):
                _unsupported(f"CRC '{d.name}' must use the score's bit order for input and output")
            if d.xorout not in (0, (1 << d.width) - 1):
                _unsupported(f"CRC '{d.name}' requires zero or all-ones xorout")
        config = (d.poly, d.width)
        if self.poly is not None and self.poly != config:
            _unsupported("checksums with different LFSR polynomials or widths in one score")
        self.poly = config
        names = crc_range(block, f)
        covered = [s.f for s in block if s.kind == "field" and s.f.name in names]
        if not covered or any(id(p) in self.feeds or p.type.kind in ("parity", "crc") for p in covered):
            _unsupported(f"checksum '{f.name}' needs a nonoverlapping field range in its own branch")
        self.starts[id(covered[0])] = d
        self.feeds.update(map(id, covered))
        self.checks[id(f)] = d

    def symbol_beat(self, code, count):
        c = self.c
        c.i([imm(code, "L.SYM")], pause=count == 1)
        if count > 1:
            self.cnt(count - 1)
            loop = self.lab("repeat")
            c.label(loop)
            self.check(loop, counter=True)
        self.kind_bit = False

    def constants(self, bits, feed=False):
        for bit, run in groupby(bits):
            count = len(list(run))
            if not feed:
                self.symbol_beat(self.codes()[bit], count)
                continue
            for _ in range(count):
                self.c.i([imm(self.codes()[bit], "L.SYM")])
                self.c.i([imm(bit, "LF0.ST")], pause=True)
        self.kind_bit = False

    def capture(self, moves=()):
        self.c.i(["L.IN -> S1.RX", *moves])

    def peer_symbol(self, s, name):
        c = self.c
        code = self.x.txp.code_of["peer:" + name]
        want = expected_level(self.x.score, self.x.score.clock_for(), self.x.score.symbol(s.name), s.args,
                              self.wire, self.sample.frac)
        self.rx_fields.append(s.name)
        for _ in range(s.count):
            self.symbol_beat(code, 1)
            # This is a raw sample for a peer symbol (the data LUT may reverse polarity).
            slot = self.sample.idx
            c.i(["L.CAP -> ACC.LD"])
            c.i([imm(1 << slot, "ACC.AND")])
            c.i(["! #1 -> S1.RX", "? ZERO -> S1.RX"], when="ACC.Z")
            if want != "x":
                pred = "?" if want == "1" else "!"
                c.i([f"{pred} #15 -> FLAGS.SET"], when="ACC.Z", note=f"check peer symbol {name}")

    def field(self, s):
        x, c, f = self.x, self.c, s.f
        own = s.owner == x.role
        if f.asm is not None or f.model is not None or f.notify:
            _unsupported(f"field '{f.name}' uses a custom implementation")
        if (f.type.order or x.order) != x.order:
            _unsupported(f"field '{f.name}' overrides the score's bit order")
        if id(f) in self.starts:
            d = self.starts[id(f)]
            initial = _rev(d.init, d.width)
            for k in range((d.width + 7) // 8):
                c.i([imm((initial >> (8 * k)) & 255, f"LF0.B{k}")])
        feed = id(f) in self.feeds
        d = self.checks.get(id(f))
        if d:
            if not own:
                self.rx_fields.append(f.name)
            self.checksum(d, own)
            return
        width = field_bits(s)
        if width is None or not 1 <= width <= 65535:
            _unsupported(f"field '{f.name}' has no supported fixed width")
        reg = self.selectors.get(f.name)
        if reg and (width > 8 or f.type.kind not in ("bit", "u")):
            _unsupported(f"switch selector '{f.name}' must be an unsigned field of at most eight bits")
        if f.expect is not None and f.value is not None:
            _unsupported(f"field '{f.name}' has both a value and an expectation")
        value = f.value if f.value is not None else f.expect
        if value is not None and (not isinstance(value, Num) or (own and f.expect is not None)):
            _unsupported(f"field '{f.name}' needs a literal value or a literal receive expectation")
        if own and value is not None:
            self.constants(_bits(value.value, width, x.order), feed)
            if reg:
                c.i([imm(value.value, reg)])
            return
        (self.tx_fields if own else self.rx_fields).append(f.name)
        if reg or value is not None:
            # The same transmitted-order bit indices apply to local fields and peer selectors.
            # Capture the narrow value before selecting a branch; wide literal checks stay bitwise.
            if reg:
                c.i(["ZERO -> ACC.LD"])
            expected = _bits(value.value, width, x.order) if value is not None else [None] * width
            for i, bit in enumerate(expected):
                guard = "S0.BIT" if own else "L.IN0"
                if not own:
                    self.symbol_beat(x.txp.code_of["peer:bit"], 1)
                if reg:
                    shift = width - 1 - i if x.msb else i
                    c.i([f"? #{1 << shift} -> ACC.OR"], when=guard)
                if bit is not None:
                    pred = "!" if bit else "?"
                    c.i([f"{pred} #15 -> FLAGS.SET"], when=guard, note=f"check '{f.name}'")
                if own:
                    moves = ["ZERO -> S0.ADV"] + (["S0.BIT -> LF0.ST"] if feed else [])
                    self.stage("S0.BIT", "S0.BIT", moves)
                    c.i([], pause=True)
                else:
                    self.capture(["L.IN -> LF0.ST"] if feed else [])
            if reg:
                c.i([f"ACC -> {reg}"])
            return
        if own:
            self.tx_loop(width, "S0.BIT", "S0.BIT", ["ZERO -> S0.ADV"] + (["S0.BIT -> LF0.ST"] if feed else []))
        else:
            self.rx_loop(width, lambda: self.capture(["L.IN -> LF0.ST"] if feed else []))

    def tx_loop(self, width, src, guard, moves, invert=False):
        if width > 1:
            self.cnt(width - 1)
        loop = self.lab("tx")
        self.stage(src, guard, moves, invert=invert, loop_label=loop)
        if width > 1:
            self.check(loop, counter=True)
        else:
            self.c.i([], pause=True)

    def rx_loop(self, width, sample):
        c = self.c
        code = self.x.txp.code_of["peer:bit"]
        if width > 1:
            self.cnt(width - 1)
        self.symbol_beat(code, 1)
        loop, done = self.lab("rx"), self.lab("rx_done")
        c.label(loop)
        sample()
        if width > 1:
            c.i([], goto=done, jmode="if", jcond="CNT0.Z")
            c.i([imm(code, "L.SYM"), "ZERO -> CNT0.DEC"])
            c.i([], goto=loop, pause=True)
            c.label(done)

    def checksum(self, d, own):
        c = self.c
        if own:
            self.tx_loop(d.width, "LF0.O", "LF0.OUT", ["LF0.O -> LF0.ST"], invert=bool(d.xorout))
            return

        def sample():
            c.i(["LF0.O -> ACC.LD"])
            c.i(["L.IN -> ACC.CMP", "L.IN -> S1.RX", "LF0.O -> LF0.ST"])
            pred = "?" if d.xorout else "!"
            c.i([f"{pred} #15 -> FLAGS.SET"], when="ACC.Z", note=f"check {d.name}")

        self.rx_loop(d.width, sample)

    def block(self, steps):
        c = self.c
        for s in steps:
            if s.kind == "sym":
                name = inst_name(self.x.score.symbol(s.name), s.args)
                if s.owner == self.x.role:
                    self.symbol_beat(self.x.txp.code_of[name], s.count)
                else:
                    self.peer_symbol(s, name)
            elif s.kind == "const" and s.owner == self.x.role:
                self.constants(s.bits or [b for byte in s.data for b in _bits(byte, 8, self.x.order)])
            elif s.kind == "gap":
                beats = gap_beats(s, self.x.clk.period)
                if beats:
                    self.symbol_beat(0, beats)
            elif s.kind == "field":
                self.field(s)
            elif s.kind == "switch":
                join = self.lab("join")
                arms = [(key, body, self.lab("case")) for key, body in s.cases]
                c.i([f"{self.selectors[s.name]} -> ACC.LD"])
                for key, _, label in arms:
                    if not 0 <= key <= 255:
                        _unsupported(f"switch literal {key} must fit in a byte")
                    c.i([imm(key, "ACC.CMP")])
                    c.i([], goto=label, jmode="if", jcond="ACC.Z")
                self.block(s.body)
                c.i([], goto=join)
                for i, (_, body, label) in enumerate(arms):
                    self.kind_bit = False
                    c.label(label)
                    self.block(body)
                    if i + 1 < len(arms):
                        c.i([], goto=join)
                c.label(join)
                self.kind_bit = False
            else:
                _unsupported(f"step '{s.describe()}'")

    def emit(self):
        x, c = self.x, self.c
        c.label("frame")
        self.block(x.frame)
        if self.rx_fields:
            c.i(["#2 -> S1.CTL"], note="flush the final receive byte")
        c.label("idle")
        c.i(["ZERO -> L.SYM", "? HOST.IN -> NULL"], when="HOST.INV", goto="frame",
            jmode="if", jcond="HOST.INV", pause=True)
        c.i([], goto="idle", pause=True)
        x.b.block(".line 0", [f"inc {x.clk.inc}", f"mod {x.clk.mod}", f"taps {x.tap_text()}",
                             f"pins A=P{x.rxp.pina}", f"lut0 0x{x.rxp.lut0:08X}", "lut1 0x00000000",
                             f"snap tap{self.sample.idx}", "ctl run"])
        emit_out_pins(x, 0)
        if self.tx_fields:
            x.b.block(".stream 0", ["mode tx", f"order {x.order}", f"start {TX_BASE}", "len 0"])
            x.host["tx_stream"] = {"stream": 0, "base": TX_BASE, "fields": list(dict.fromkeys(self.tx_fields)),
                                   "layout": "pack active-branch fields contiguously in wire order; rewind before go"}
        if self.rx_fields:
            x.b.block(".stream 1", ["mode rx", f"order {x.order}", f"start {RX_BASE}", f"len {RX_CAP}"])
            x.host["rx_stream"] = {"stream": 1, "base": RX_BASE, "fields": list(dict.fromkeys(self.rx_fields)),
                                   "capacity_bytes": RX_CAP, "layout": "peer symbols and active fields in wire order; "
                                   "each frame pads to the next byte"}
        if self.poly:
            poly, width = self.poly
            x.b.cfg.append(f".lfsr 0 poly=0x{poly:X} width={width}")
        emit_threads(x, [(0, 0, 0, f"L0.TAP{self.sample.idx}", "idle")])
        x.host["verify_flag"] = 15
        x.notes.append("HOST.IN starts a frame. F15 latches a peer symbol, literal, parity or CRC mismatch.")


def compile_shared_gen(x):
    score, role = x.score, x.role
    clock = score.clock_for()
    shared = [w for w in score.all_wires() if w.dir == "shared"]
    if len(shared) != 1 or shared[0].drive != "open-drain" or clock.roles[role].stretch or score.aborts:
        _unsupported("requires one open-drain shared wire, with no stretch or event abort")
    if score.bits.invert:
        _unsupported("invert coding")
    if wire_idle(score, shared[0]) != "z":
        _unsupported("the shared wire must idle released")
    wire = shared[0].name
    p, o = x.bind.get(wire, (None, None))
    if p is None or o is None or o >= 8:
        raise CompileError("E-BIND", f"shared wire '{wire}' needs an input and a bidirectional output O0..O7")
    x.shape = frame_shape(score, switches=True)
    if x.shape.periodic:
        _unsupported("periodic transmissions")
    x.frame = x.shape.frame
    steps = [s for block in _blocks(x.frame) for s in block]
    peers = [s for s in steps if s.kind == "sym" and s.owner != role]
    driven = [w.name for w in score.all_wires() if w.name == wire or role in score.wire_owners(w)]
    samples = explicit_samples(score, clock, role, x.clk.period, (wire,))
    if set(samples) != {wire} or len(samples[wire]) != 1:
        _unsupported(f"requires one sample point on '{wire}'")
    phase, = samples[wire]
    if not 0 < phase < 1:
        _unsupported("requires an interior receive tap with time to stage the next beat")
    bit = score.symbol(DATA_SYMBOL)
    if bit is None or len(bit.params) != 1:
        _unsupported("requires a one-parameter data symbol")
    lv = [expected_level(score, clock, bit, (b,), wire, phase) for b in (0, 1)]
    if set(lv) != {"0", "1"}:
        _unsupported(f"the sample point on '{wire}' must distinguish both data values")
    x.taps, x.slots = plan_taps(score, role, x.clk, driven, samples, extra_symbols=[s.name for s in peers])
    pts = [t.frac for t in x.taps]
    starts = [0, *pts]
    tap = x.slots[wire, phase]
    lut = _lut_slot(tap)
    x.rxp = RxPlan(lut if lv[0] == "0" else lut ^ 0xFFFFFFFF, 0, p, None, "", 0, "shared data bit = IN0")

    def vector(sym, args):
        return {w: intervals_for(clock, pts, seg_levels(score, clock, sym, args, w)) for w in driven}

    zero, one = (vector(bit, (b,)) for b in (0, 1))
    if any(zero[w] != one[w] for w in driven if w != wire):
        _unsupported("peer data may not select a controller output waveform")
    # Drive only the common low prefix before the receive sample. This emits
    # the 1-Wire read-slot initiation and leaves clocked MDIO/SWD data released.
    release = False
    lead = []
    for start, a, b in zip(starts, zero[wire], one[wire]):
        release |= start >= phase or a != "0" or b != "0"
        lead.append("z" if release else "0")
    vectors = {"peer:bit": {**zero, wire: tuple(lead)}}
    for s in peers:
        sym = score.symbol(s.name)
        vectors["peer:" + inst_name(sym, s.args)] = {**vector(sym, s.args), wire: ("z",) * len(starts)}
    x.txp = plan_tx(score, role, driven, x.taps, peer_vectors=vectors.items())
    SharedGen(x, wire).emit()
