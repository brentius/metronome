"""Sender template: a generated beat clock and one thread per beat walking the frame as a state machine.

Timing model of every burst (SPEC B 5, 10): the burst triggered by boundary k stages the symbol of beat k+1, which is
committed at boundary k+1.  Each step of the frame has an *enter* burst (stages the step's first beat, sets counters
up) and, for a multi-beat step, loop bursts, one per further beat.  A loop is checked with a jump on the state its own
burst produced (`pause goto L ifnot COND`), so a loop of n beats costs n bursts and the exit falls through into the
next step, whose enter burst stages the first beat after the loop.
"""
from __future__ import annotations

from itertools import groupby

from score.model import DATA_SYMBOL, expand_wave, nseg, pulled_level

from .ctx import CONST_BASE, RX_BASE, TX_BASE, Ctx, emit_init_thread, emit_out_pins, emit_threads
from .emit import imm
from .flatten import Step, crc_range, field_bits, gap_beats
from .plan import CompileError, wire_idle


def _rev(v, w):
    r = 0
    for i in range(w):
        if v >> i & 1:
            r |= 1 << (w - 1 - i)
    return r


class TxGen:
    def __init__(self, x: Ctx):
        self.x = x
        self.c = x.b.cores[0]
        self.n = 0
        self.kind_bit = False        # does the staged symbol already carry the data family's kind?
        self.gate = 0                # beats of capture-gate bookkeeping owed after a full-duplex loop
        # Runtime shifter state.  Reset LEN=0 means eight bits, LSB first.
        self.cfg_sh: dict = {"SH0": (8, False)}
        self.crc = None              # CrcDecl of the frame's crc field
        self.crc_reload = []
        self.covered: set = set()    # field names fed to the LFSR
        self.stream_tx = False
        self.const_bytes = b""
        self.const_steps = 0
        self.const_remaining = 0
        self.mailbox = False
        self.dup = None              # (own field step, peer field step) of a || pair
        self.dup_width = None        # fixed duplex capture length (None for stream-delimited SPI)
        self.hk: list = []           # housekeeping moves, one per idle beat after the frame
        self.fuse_first = False
        bits = x.score.bits
        self.differential = bits.differential
        self.stuff = bits.stuff
        self.run_counters = {}
        if self.stuff:
            _, limit, kind = self.stuff
            if not 1 <= limit <= 65535:
                raise CompileError("E-UNSUPPORTED", "stuffing run length must fit a 16-bit counter")
            counted = {"ones": (1,), "zeros": (0,), "equal": (0, 1)}[kind]
            self.run_counters = {v: i + 1 for i, v in enumerate(counted)}
        self.ref_wire = None
        if self.differential is not None:
            sd = x.score.symbol(DATA_SYMBOL)
            if sd and sd.params:
                self.ref_wire = next((w for w, wave, _ in sd.waves if sd.params[0] in wave), None)
            if not x.txp or self.ref_wire not in x.txp.wires:
                raise CompileError("E-UNSUPPORTED", "differential coding needs a driven data symbol reference wire")

    # ---- helpers ------------------------------------------------------------------------------------------------
    def lab(self, tag=""):
        self.n += 1
        return f"S{self.n}{tag}"

    def codes(self):
        t = self.x.txp
        if not t.family_codes:
            raise CompileError("E-NAMES", f"role {self.x.role}: no data symbol '{DATA_SYMBOL}' to carry coded bits")
        if t.family_k != 1:
            raise CompileError("E-UNSUPPORTED", f"role {self.x.role}: the data symbol '{DATA_SYMBOL}' carries "
                                                f"{t.family_k} relevant data bits per beat; the sender drives exactly one")
        return t.family_codes[(0,)], t.family_codes[(1,)]

    def cnt(self, p):
        if not 0 <= p <= 65535:
            raise CompileError("E-UNSUPPORTED", "repeat length exceeds a 16-bit beat counter")
        c = self.c
        c.i([imm(p & 0xFF, "CNT0.LO")])
        if p > 255:
            c.i([imm(p >> 8, "CNT0.HI")])

    def gate_move(self):
        """Capture-gate bookkeeping owed to this burst (flag 0, the gate of the full-duplex capture thread)."""
        if self.gate == 2:
            self.gate -= 1
            return ["ZERO -> FLAGS.SET"]
        if self.gate == 1:
            self.gate -= 1
            return ["ZERO -> FLAGS.CLR"]
        return []

    def stage(self, src, guard, extra=(), invert=False, loop_label=None, physical=False):
        """Instructions that stage the coded bit read from port `src` (`guard`: the same bit as a condition).

        L.DBIT writes symbol bit 0 only, so it is used when the two data codes differ in that bit alone and the
        staged symbol already has the data kind; otherwise the code of bit 0 is written and L.XOR flips it."""
        c = self.c
        c0, c1 = self.codes()
        invert = bool(invert) ^ (not physical and bool(self.x.score.bits.invert))
        a, b = (c1, c0) if invert else (c0, c1)           # staged code for bit value 0 / 1
        # the inverted single-bit form costs two moves; with two extra moves it would exceed 3 per instruction
        if (a ^ b) == 1 and not ((a & 1) and len(extra) > 1):
            if not self.kind_bit:
                c.i([imm(a, "L.SYM")])
                self.kind_bit = True
            if loop_label:
                c.label(loop_label)
            if (a & 1) == 0:                      # bit value 1 stages symbol bit 0 = 1: copy the bit
                c.i([f"{src} -> L.DBIT", *extra])
            else:                                 # inverted: the bit value 0 stages symbol bit 0 = 1
                c.i(["? ZERO -> L.DBIT", "! #1 -> L.DBIT", *extra], when=guard)
        else:
            if loop_label:
                c.label(loop_label)
            c.i([imm(a, "L.SYM")])
            c.i([f"? {imm(a ^ b, 'L.XOR')}", *extra], when=guard)
            self.kind_bit = True

    def reset_run(self, counter, guard=None, pred=""):
        limit = self.stuff[1]
        self.c.i([pred + imm(limit & 255, f"CNT{counter}.LO")], when=guard)
        if limit > 255:
            self.c.i([pred + imm(limit >> 8, f"CNT{counter}.HI")], when=guard)

    def reset_coding(self, symbol=None):
        for counter in self.run_counters.values():
            self.reset_run(counter)
        if self.ref_wire is None:
            return
        score = self.x.score
        if symbol is None:
            wire = score.wire(self.ref_wire)
            level = wire_idle(score, wire)
            if level == "z":
                level = str(pulled_level(wire))
        else:
            # A bypass updates the reference only for an explicit final level
            # on the coding wire. Unspecified, unknown and held levels keep it.
            sdef = score.symbol(symbol.name)
            drive = next(((wave, pos) for w, wave, pos in sdef.waves if w == self.ref_wire), None)
            if drive is None:
                return
            raw = expand_wave(drive[0], sdef.params, symbol.args, nseg(score.clock_for()), drive[1])
            level = next((v for v in reversed(raw) if v != "."), None)
        if level in ("0", "1", "z"):
            self.c.i([imm(int(level != "0"), "ACC.LD")], note="reset differential reference")

    def physical_bit(self, src, guard, extra=(), invert=False, literal=None):
        if self.differential is None:
            if literal is None:
                self.stage(src, guard, extra, invert=invert)
            else:
                self.c.i([imm(self.codes()[literal ^ int(self.x.score.bits.invert)], "L.SYM")])
                self.kind_bit = True
            return
        # ACC holds the physical reference, so the final inversion cancels when toggling.
        if literal is None:
            pred = "?" if self.differential ^ int(invert) else "!"
            self.c.i([f"{pred} #1 -> ACC.XOR"], when=guard)
        elif literal == self.differential:
            self.c.i(["#1 -> ACC.XOR"])
        self.kind_bit = False
        self.stage("ACC", "ACC.Z", extra, invert=True, physical=True)

    def coded_stage(self, src, guard, extra=(), invert=False, loop_label=None, literal=None):
        if not self.stuff and self.differential is None and literal is None:
            self.stage(src, guard, extra, invert=invert, loop_label=loop_label)
            return
        c = self.c
        if loop_label:
            c.label(loop_label)
        if self.stuff:
            resume = loop_label or self.lab("bit")
            if not loop_label:
                c.label(resume)
            for bit, counter in self.run_counters.items():
                data = self.lab("data")
                c.i([], goto=data, jmode="ifnot", jcond=f"CNT{counter}.Z")
                stuffed = self.stuff[0]
                self.physical_bit(None, None, literal=1 - bit if stuffed is None else stuffed)
                self.reset_run(counter)
                c.i([], goto=resume, pause=True)
                c.label(data)
            for bit, counter in self.run_counters.items():
                if literal is None:
                    pred = "?" if bit ^ int(invert) else "!"
                    c.i([f"{pred} ZERO -> CNT{counter}.DEC"], when=guard)
                    self.reset_run(counter, guard, "!" if pred == "?" else "?")
                elif literal == bit:
                    c.i([f"ZERO -> CNT{counter}.DEC"])
                else:
                    self.reset_run(counter)
            # Either the prior data class or a bypass class can reach this point.
            self.kind_bit = False
        self.physical_bit(src, guard, extra, invert, literal)

    def check(self, label, jcond=None, counter=False):
        c = self.c
        if counter:
            c.i(["ZERO -> CNT0.DEC"], goto=label, jmode="ifnot", jcond="CNT0.Z", pause=True)
        else:
            c.i([], goto=label, jmode="ifnot", jcond=jcond, pause=True)

    # ---- steps --------------------------------------------------------------------------------------------------
    def sym(self, s: Step):
        x, c = self.x, self.c
        name = f"{s.name}({','.join(map(str, s.args))})" if s.args else s.name
        code = x.txp.code_of[name]
        c.label(self.lab())
        g = self.gate_move()
        self.reset_coding(s)
        if s.count == 1:
            c.i([imm(code, "L.SYM"), *g], pause=True, note=f"stage {name}")
        else:
            c.i([imm(code, "L.SYM"), *g], note=f"stage {name} x{s.count}")
            self.cnt(s.count - 1)
            ll = self.lab("l")
            c.label(ll)
            self.check(ll, counter=True)
        self.kind_bit = s.name == DATA_SYMBOL

    def mailbox_field(self, s: Step, w, feed):
        x, c = self.x, self.c
        c.label(self.lab())
        self.mailbox = True
        x.host["mailbox_in"].append(s.f.name)
        if x.msb and w < 8:
            # Host bytes are right-aligned; shift them into the MSB positions after loading.
            cfg = (8, True)
        else:
            cfg = (w, x.msb)
        if self.cfg_sh["SH0"] != cfg:
            # Runtime CFG commits on this instruction's write edge. D31 makes a
            # simultaneous LD consume the old configuration, so LD follows in
            # the next instruction; no idle instructions are needed here.
            c.i([imm((cfg[0] & 0xF) | (0x10 if cfg[1] else 0), "SH0.CFG")],
                note=f"configure {s.f.name} shifter width")
            self.cfg_sh["SH0"] = cfg
        c.i(["HOST.IN -> SH0.LD"], note=f"{s.f.name}: byte from the host mailbox")
        if x.msb and w < 8:
            # MSB mode shifts out from bit 7, but the host writes the value right-aligned: shift it up first.  LEN is
            # 8 so DONE comes after the (8 - w) alignment shifts plus the w data shifts.
            for _ in range(8 - w):
                c.i(["ZERO -> SH0.SH"], note="align a narrow msb-first field")
        ll = self.lab("l")
        extra = ["ZERO -> SH0.SH"] + ([f"SH0.O -> LF{feed}.ST"] if feed is not None else [])
        self.coded_stage("SH0.O", "SH0.OUT", extra, loop_label=ll)
        self.check(ll, jcond="SH0.DONE")

    def stream_field(self, s: Step, w, feed, variable):
        x, c = self.x, self.c
        c.label(self.lab())
        self.stream_tx = True
        if x.host["tx_stream"] is None:
            x.host["tx_stream"] = {"stream": 0, "base": TX_BASE, "fields": []}
        x.host["tx_stream"]["fields"].append(s.f.name)
        ll = self.lab("l")
        extra = ["ZERO -> S0.ADV"] + ([f"S0.BIT -> LF{feed}.ST"] if feed is not None else [])
        if variable:
            self.coded_stage("S0.BIT", "S0.BIT", extra, loop_label=ll)
            self.check(ll, jcond="S0.END")
        else:
            p = w - 1
            if p:
                self.cnt(p)
            self.coded_stage("S0.BIT", "S0.BIT", extra, loop_label=ll)
            if p:
                self.check(ll, counter=True)
            else:
                c.i([], pause=True)

    def duplex(self, s: Step, variable):
        """A duplex pair uses separate TX/RX streams and a dedicated capture thread."""
        x, c = self.x, self.c
        if self.dup or (variable and self.stream_tx) or self.const_bytes or not x.rxp:
            raise CompileError("E-UNSUPPORTED", "'||' needs both streams and a sampled peer bit")
        side = s.sides
        own = [t for t in side if len(t) == 1 and t[0].kind == "field" and t[0].owner == x.role]
        peer = [t for t in side if len(t) == 1 and t[0].kind == "field" and t[0].owner != x.role]
        if not own or not peer:
            raise CompileError("E-UNSUPPORTED", "'||' sides must be one field each")
        f_own, f_peer = own[0][0], peer[0][0]
        width = field_bits(f_own)
        if not width or width != field_bits(f_peer) or (variable and width % 8):
            raise CompileError("E-UNSUPPORTED", "'||' needs equal fixed widths (whole bytes in a repeated pair)")
        if any(t.f.value is not None or t.f.expect is not None for t in (f_own, f_peer)):
            raise CompileError("E-UNSUPPORTED", "computed or checked '||' fields are not compiled")
        self.dup = (f_own, f_peer)
        self.stream_tx = True
        if x.host["tx_stream"] is None:
            x.host["tx_stream"] = {"stream": 0, "base": TX_BASE, "fields": []}
        x.host["tx_stream"]["fields"].append(f_own.f.name)
        x.host["rx_stream"] = {"stream": 1, "base": RX_BASE, "fields": [f_peer.f.name]}
        c.label(self.lab())
        if not variable:
            if width > 8 * (RX_BASE - TX_BASE):
                raise CompileError("E-FIT-RAM", "fixed duplex field exceeds the TX stream's RAM region")
            sample = [t for t in x.taps if "sample" in t.why][-1]
            if sample.T // x.clk.inc < 5:
                raise CompileError("E-TIME-IO", "'||' capture tap leaves fewer than five cycles to open its gate")
            self.dup_width = width
            x.host["rx_stream"]["layout"] = f"{width} bits per frame in wire order, padded to a byte"
            self.stage("S0.BIT", "S0.BIT", ["ZERO -> S0.ADV"])
            c.i([], pause=True)
            c.i(["ZERO -> FLAGS.SET"], note="first duplex bit is on the pins")
            if width > 1:
                if width > 2:
                    self.cnt(width - 2)
                ll = self.lab("dup")
                self.stage("S0.BIT", "S0.BIT", ["ZERO -> S0.ADV"], loop_label=ll)
                if width > 2:
                    self.check(ll, counter=True)
                else:
                    c.i([], pause=True)
            return
        # enter: stage the first bit (the previous beat is not a data beat)
        self.stage("S0.BIT", "S0.BIT", ["ZERO -> S0.ADV"])
        ll = self.lab("l")
        self.check(ll, jcond="S0.END")        # loops when the stream goes on; falls through when it ends after one bit
        # loop: the previous beat was a data beat
        self.stage("S0.BIT", "S0.BIT", ["ZERO -> S0.ADV", "ZERO -> FLAGS.SET"], loop_label=ll)
        self.check(ll, jcond="S0.END")
        self.kind_bit = True
        self.gate = 2

    def const_step(self, s: Step):
        c = self.c
        if s.bits:
            for bit, run in groupby(s.bits):
                count = sum(1 for _ in run)
                if count == 1:
                    self.coded_stage(None, None, literal=bit)
                    c.i([], pause=True)
                else:
                    self.cnt(count - 1)
                    loop = self.lab("const")
                    self.coded_stage(None, None, literal=bit, loop_label=loop)
                    self.check(loop, counter=True)
            return
        if not s.data:
            return
        if self.dup:
            raise CompileError("E-UNSUPPORTED", "const bytes and '||' need the same stream")
        self.const_bytes += s.data
        if len(self.const_bytes) > 2048 - CONST_BASE:
            raise CompileError("E-FIT-RAM", "constant bytes exceed the reserved data RAM region")
        c.label(self.lab())
        ll = self.lab("l")
        if self.const_steps > 1:
            self.cnt(8 * len(s.data) - 1)
        self.coded_stage("S1.BIT", "S1.BIT", ["ZERO -> S1.ADV"], loop_label=ll)
        if self.const_steps == 1:
            self.check(ll, jcond="S1.END")
        else:
            self.check(ll, counter=True)
        self.const_remaining -= 1
        if not self.const_remaining:
            self.hk.append("#1 -> S1.CTL")

    def crc_step(self, s: Step):
        c = self.c
        d = self.crc
        inv = d.xorout == (1 << d.width) - 1
        c.label(self.lab())
        if d.width > 1:
            self.cnt(d.width - 1)
        ll = self.lab("l")
        self.coded_stage("LF0.O", "LF0.OUT", ["LF0.O -> LF0.ST"], invert=inv, loop_label=ll)
        if d.width > 1:
            self.check(ll, counter=True)
        else:
            c.i([], pause=True)
        self.hk.extend(self.crc_reload)

    def gap_step(self, s: Step):
        """Idle beats.  Housekeeping moves (LFSR reload, stream rewind) take one of the first idle beats each."""
        x, c = self.x, self.c
        n = gap_beats(s, x.clk.period)
        hk = self.hk
        self.reset_coding()
        if n == 0 and not hk:
            return
        c.label(self.lab("g"))
        c.i(["ZERO -> L.SYM"], note="idle")
        self.kind_bit = False
        if hk:
            c.i([hk[0]], pause=True, note="housekeeping")
            for mv in hk[1:]:
                c.label(self.lab("h"))
                c.i([mv], pause=True, note="housekeeping")
            rest = n - len(hk)
            if rest > 0:
                c.label(self.lab("c"))
                if rest > 1:
                    self.cnt(rest - 1)
                ll = self.lab("l")
                c.label(ll)
                self.check(ll, counter=True)
        else:
            if n == 1:
                c.i([], pause=True)
            else:
                self.cnt(n - 1)
                ll = self.lab("l")
                c.label(ll)
                self.check(ll, counter=True)
        self.hk = []


def prepass(x: Ctx, g: TxGen):
    frame = x.frame
    crc_steps = [s for s in frame if s.kind == "field" and s.f.type.kind == "crc"]
    par_steps = [s for s in frame if s.kind == "field" and s.f.type.kind == "parity"]
    if len(crc_steps) + len(par_steps) > 1:
        raise CompileError("E-UNSUPPORTED", "more than one crc or parity field in a frame (one LFSR is used)")
    if x.score.bits.invert and (x.rxp is not None or any(s.kind == "star" for s in frame)):
        raise CompileError("E-UNSUPPORTED", "'invert' with a sampled input (full duplex) is not compiled yet")
    if par_steps:
        # Parity is a width-1 CRC: poly 1 makes the LFSR a running XOR of the covered bits.  Shifting the parity bit
        # out through LF0.ST returns the register to 0, so no reload is needed between frames.  Odd = xorout 1.
        from score.ast import CrcDecl
        s = par_steps[0]
        lsb = x.order == "lsb"
        g.crc = CrcDecl(f"parity_{s.f.type.parity}", 1, 1, 0, lsb, lsb, 1 if s.f.type.parity == "odd" else 0)
        g.covered = crc_range(frame, s.f)
        if not g.covered:
            raise CompileError("E-UNSUPPORTED", f"parity '{s.f.name}': covered fields not found in the frame")
    if crc_steps:
        s = crc_steps[0]
        d = x.crc_decl(s.f.type.crc)
        if (s.f.type.order or x.order) != x.order or not (d.refin == d.refout == (x.order == "lsb")):
            raise CompileError("E-UNSUPPORTED", f"crc '{d.name}': refin/refout must equal the bit order "
                                                f"({x.order} first) to run on the LFSR bit-serially")
        full = (1 << d.width) - 1
        if d.xorout not in (0, full):
            raise CompileError("E-UNSUPPORTED", f"crc '{d.name}': xorout {d.xorout:#x} is neither 0 nor all ones")
        g.crc = d
        g.covered = crc_range(frame, s.f)
        init = _rev(d.init, d.width)
        for k in range((d.width + 7) // 8):
            byte = (init >> (8 * k)) & 0xFF
            move = imm(byte, f"LF0.B{k}")
            g.crc_reload.append(move)
            x.init_moves.append(move)
    g.const_remaining = g.const_steps = sum(s.kind == "const" and bool(s.data) for s in frame)


def gen_tx(x: Ctx) -> TxGen:
    g = TxGen(x)
    prepass(x, g)
    c = g.c
    steps = x.frame
    # The first field can be reached both after reset and after the frame
    # loop. A reset default is only a safe entry fact when the last field
    # leaves that same configuration behind.
    mailbox_widths = [field_bits(s) for s in steps if s.kind == "field"
                      and s.f.type.kind not in ("crc", "parity", "bytes")
                      and field_bits(s) is not None and field_bits(s) <= 8]
    if mailbox_widths:
        last = mailbox_widths[-1]
        final_cfg = (8 if x.msb and last < 8 else last, x.msb)
        if final_cfg != (8, False):
            g.cfg_sh["SH0"] = None
    mailbox_frame = any(s.kind == "field" and s.f.type.kind not in ("crc", "parity", "bytes")
                        and (field_bits(s) or 99) <= 8 for s in steps)
    first = steps[0] if steps else None
    g.fuse_first = bool(first and first.kind == "sym" and first.count == 1 and mailbox_frame
                        and not g.stuff and g.differential is None)
    c.label("frame")
    g.reset_coding()
    for i, s in enumerate(steps):
        if s.owner != x.role and s.kind not in ("gap", "star", "dup"):
            raise CompileError("E-UNSUPPORTED", f"step '{s.describe()}' is owned by {s.owner}; the sender template "
                                                f"transmits only its own steps")
        if i == 1 and g.fuse_first:
            c.label("after0")
        if s.kind == "sym":
            g.sym(s)
        elif s.kind == "const":
            g.const_step(s)
        elif s.kind == "gap":
            g.gap_step(s)
        elif s.kind == "star":
            if len(s.body) != 1 or s.body[0].kind != "dup":
                raise CompileError("E-UNSUPPORTED", "a repeated block must be one '||' pair of byte fields")
            g.duplex(s.body[0], variable=True)
        elif s.kind == "dup":
            g.duplex(s, variable=False)
        elif s.kind == "field":
            t = s.f.type
            if g.stuff or g.differential is not None:
                if (t.order or x.order) != x.order:
                    raise CompileError("E-UNSUPPORTED", f"coded field '{s.f.name}' overrides the score's bit order")
            if t.kind in ("crc", "parity"):
                g.crc_step(s)
            elif s.f.value is not None or s.f.expect is not None:
                raise CompileError("E-UNSUPPORTED", f"field '{s.f.name}': computed or checked values are not compiled yet")
            else:
                feed = 0 if s.f.name in g.covered else None
                w = field_bits(s)
                if t.kind == "bytes":
                    if t.until is None and w is None:
                        raise CompileError("E-UNSUPPORTED", f"field '{s.f.name}': bytes[N] with a computed length")
                    g.stream_field(s, w, feed, variable=w is None)
                elif w is not None and w <= 8:
                    g.mailbox_field(s, w, feed)
                else:
                    g.stream_field(s, w, feed, variable=False)
        else:
            raise CompileError("E-UNSUPPORTED", f"step '{s.describe()}' in a sender frame")
    if g.hk:
        c.i(["ZERO -> L.SYM"], note="idle (housekeeping beats)")
        c.i([g.hk[0]], pause=True, note="housekeeping")
        for mv in g.hk[1:]:
            c.i([mv], pause=True, note="housekeeping")
        g.hk = []
    return g


def finish_tx(x: Ctx, g: TxGen):
    """Idle state, init thread, line, pins, streams, LFSR: everything outside the frame steps."""
    c = g.c
    t = x.txp
    needs_go = not g.mailbox
    c.label("idle")
    clr = ["ZERO -> FLAGS.CLR"] if g.dup and g.dup_width is None else []
    if g.fuse_first:
        first = x.frame[0]
        name = f"{first.name}({','.join(map(str, first.args))})" if first.args else first.name
        code = t.code_of[name]
        # HOST.INV is sampled ONCE, by one instruction that both stages the symbol and jumps.  The old pair
        # "stage if INV; jump if INV" sampled it twice: a mailbox byte landing between the two was consumed with the
        # first symbol never staged, and the byte was lost (12-cycle idle loop at 10 Mbaud).  The symbol comes from
        # R0 (loaded by the init thread) because an immediate would share the instruction's imm field with the jump
        # target.
        x.init_moves.append(imm(code, "R0"))
        c.i(["? R0 -> L.SYM", "! ZERO -> L.SYM", *clr], when="HOST.INV", goto="after0", jmode="if", jcond="HOST.INV",
            pause=True, note="idle / first symbol (one sample of the mailbox)")
        c.i([], goto="idle", pause=True, note="idle, second beat (the not-taken path falls here)")
    else:
        mv = ["ZERO -> L.SYM", *clr]
        if needs_go:
            mv.append("? HOST.IN -> NULL")
        # the jump reads the state before the go byte is consumed, so it shares the instruction with the read
        c.i(mv, when="HOST.INV" if needs_go else None, goto="frame", jmode="if", jcond="HOST.INV", pause=True,
            note="idle: stage idle, consume the go byte, start the frame")
        c.i([], goto="idle", pause=True, note="idle, second beat (the not-taken path falls here)")
    clk = x.clk
    taps = x.tap_text()
    line = [f"inc {clk.inc}", f"mod {clk.mod}", f"taps {taps}"]
    if x.rxp:
        r = x.rxp
        line.append(f"pins A=P{r.pina}" + (f" B=P{r.pinb}" if r.pinb is not None else ""))
        line.append(f"lut0 0x{r.lut0:08X}")
        line.append(f"lut1 0x{r.lut1:08X}")
        samp = [tp for tp in x.taps if "sample" in tp.why]
        line.append(f"snap tap{samp[-1].idx}")
    line.append("ctl run")
    x.b.block(".line 0", line)
    emit_out_pins(x, 0)
    threads = [(0, 0, 0, "L0.BEAT", "idle")]
    if g.stream_tx:
        x.b.block(".stream 0", ["mode tx", f"order {'msb' if x.msb else 'lsb'}", f"start {TX_BASE}", "len 0"])
    if g.const_bytes:
        x.b.block(".stream 1", ["mode tx", f"order {'msb' if x.msb else 'lsb'}", f"start {CONST_BASE}",
                                f"len {len(g.const_bytes)}"])
        x.b.cfg.append(f".data {CONST_BASE} " + " ".join(f"0x{b:02X}" for b in g.const_bytes))
        x.host["const_stream"] = {"stream": 1, "base": CONST_BASE, "len": len(g.const_bytes)}
    if g.dup:
        capacity = 0 if g.dup_width is None else CONST_BASE - RX_BASE
        x.b.block(".stream 1", ["mode rx", f"order {'msb' if x.msb else 'lsb'}", f"start {RX_BASE}", f"len {capacity}"])
        samp = [tp for tp in x.taps if "sample" in tp.why][-1]
        rx = x.b.cores[1]
        rx.label("rx")
        if g.dup_width is None:
            rx.i(["? L.IN -> S1.RX"], when="F0", pause=True, goto="rx", note="capture while flag 0 (data beats)")
        else:
            rx.i([], goto="rx_start", jmode="if", jcond="F0")
            rx.i([], goto="rx", pause=True)
            rx.label("rx_start")
            rx.i([imm(g.dup_width & 255, "CNT2.LO")])
            if g.dup_width > 255:
                rx.i([imm(g.dup_width >> 8, "CNT2.HI")])
            rx.label("rx_bit")
            rx.i(["L.IN -> S1.RX", "ZERO -> CNT2.DEC"])
            rx.i([], goto="rx_bit", jmode="ifnot", jcond="CNT2.Z", pause=True)
            if g.dup_width % 8:
                rx.i(["#2 -> S1.CTL"], note="flush the fixed-width field's partial byte")
            rx.i(["ZERO -> FLAGS.CLR"], goto="rx", pause=True)
        threads.append((1, 1, 0, f"L0.TAP{samp.idx}", "rx"))
    if g.crc:
        d = g.crc
        x.b.cfg.append(f".lfsr 0 poly=0x{d.poly:X} width={d.width} init=0x{d.init:X}")
    x.b.cfg.append("")
    emit_threads(x, threads)
    emit_init_thread(x, 5)
