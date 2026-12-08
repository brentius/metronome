"""Lines (SPEC v2 section 3): beat generator, taps and fired bits, capture, snapshot, symbols.

v5 (BOTS/PLANS/V5_PLAN_20261207.md, D52-D55): TMMASK, MOD2, direct stream TX/RX and the line-coding table (LCT,
lines 0 and 1). Every v5 configuration bit resets to 0, which gives v4 behaviour exactly."""
from .md import m


def _le(b, off, n):
    return int.from_bytes(bytes(b[off:off + n]), "little")


def edge_sel(pin, pol, rs, fl):
    """Polarity-selected synchronised edge of input pin `pin` (0 for pin >= 13 or polarity 0)."""
    if pin >= m.N_IN_PINS or pol == 0:
        return 0
    r, f = (rs >> pin) & 1, (fl >> pin) & 1
    return r if pol == 1 else f if pol == 2 else (r | f)


MOD2_BIT = {1: 0, 2: 1, 3: 3}   # v5 MOD2_SEL -> COMMITTED bit that selects MOD2


def lct_fields(e):
    """Decode one LCT entry byte: (next_st, out0, out1, hold, q_op); RX reads q_op bit 0 as push_raw, bit 1 as err."""
    return e & 7, (e >> 3) & 1, (e >> 4) & 1, (e >> 5) & 1, (e >> 6) & 3


def lct_tx_step(e, q, tx_bit):
    """TX LCT action: (q_next, lct_sym[1:0], next_st, hold) from entry e, the line level q and the stream bit."""
    nst, out0, out1, hold, qop = lct_fields(e)
    if qop == 0:
        qn = out0
    elif qop == 1:
        qn = q ^ out0
    elif qop == 2:
        qn = tx_bit
    else:
        qn = q ^ 1
    return qn, (out1 << 1) | qn, nst, hold


class Line:
    STRIDE = m.HOST_STRIDE["LINE"]

    def __init__(self, l):
        self.l = l
        self.cfg = bytearray(self.STRIDE)
        self.HAS_LCT = l < m.N_LCT
        self.lct = None            # LctCfg of this line (lines 0, 1), set by Chip
        self.reset()

    # ---------------------------------------------------------------- configuration
    def decode(self):
        b = self.cfg
        self.INC, self.MOD = _le(b, 0x00, 2), _le(b, 0x02, 2)
        self.T = [_le(b, 0x04, 2), _le(b, 0x06, 2), _le(b, 0x08, 2)]
        self.PRE, self.WLO, self.WHI = _le(b, 0x0A, 2), _le(b, 0x0C, 2), _le(b, 0x0E, 2)
        e = b[0x10]
        self.EDGE_PIN, self.EDGE_POL, self.WEN, self.FOLLOW = e & 15, (e >> 4) & 3, (e >> 6) & 1, (e >> 7) & 1
        e = b[0x11]
        self.T0E_PIN, self.T0E_POL, self.T0SRC = e & 15, (e >> 4) & 3, (e >> 6) & 1
        self.TMMASK = (e >> 7) & 1                                       # v5 (D52)
        self.PINA, self.PINB = b[0x12] & 15, b[0x12] >> 4
        self.SNAP = b[0x13] & 3
        self.LUT0, self.LUT1 = _le(b, 0x14, 4), _le(b, 0x18, 4)
        h = b[0x1C]
        self.HPIN, self.HLVL, self.HTAP, self.HEN = h & 15, (h >> 4) & 1, (h >> 5) & 3, (h >> 7) & 1
        self.MOD2 = _le(b, 0x1D, 2)                                      # v5 (D53)
        v = b[0x1F]
        self.MOD2_SEL, self.SER_MODE, self.STR_SEL = v & 3, (v >> 2) & 3, (v >> 4) & 1
        self.LCT_EN, self.LCT_MODE = (v >> 5) & 1, (v >> 6) & 3

    def reset_cfg(self):
        self.cfg[:] = bytes(self.STRIDE)
        self.decode()

    def reset(self):
        self.reset_cfg()
        self.PH = 0
        self.RUN = self.ARM = self.REN = 0
        self.SC = self.SP = 0
        self.FIRED = 0           # bit k = tap k fired in this beat
        self.W = 0               # {B1, A2, A1, A0}
        self.SN = 0
        self.REM = 0
        self.STAGED = self.COMMITTED = 0
        self.TAPMISS = 0
        self.FIRST = 0           # no boundary yet since the line started (D28)
        self.HELD = 0
        self.hold = False
        self.beat = 0
        self.tap = [0, 0, 0]
        # v5 flops (D54, D55)
        self.lct_st = 0            # LCT state
        self.lct_q = 0             # LCT line level (TX: last emitted bit 0; RX: last received bit)
        self.LCTERR = 0            # LRT.STAT bit 1, W1C
        self.SNAP_D = 0            # snap of the previous unfrozen cycle (direct RX push timing)
        self.v5_idle()

    def v5_idle(self):
        """v5 Phase 1 values with every direct path off (frozen cycles and backdoor writes)."""
        self.tx_ok = self.tx_end = self.tx_bit = 0
        self.tx_beat = None        # (low-bit mask, low bits, lct update or None, auto_adv) of an active TX beat
        self.rx_we, self.rx_bit, self.rx_lct, self.lcterr_ev = False, 0, None, False
        self.auto_adv = False
        self.tx_stream = self.rx_stream = None

    # ---------------------------------------------------------------- combinational helpers
    @property
    def SEG(self):
        return bin(self.FIRED).count("1")

    @property
    def IN(self):
        idx = (self.REM << 4) | self.SN
        return (((self.LUT1 >> idx) & 1) << 1) | ((self.LUT0 >> idx) & 1)

    @property
    def CAP(self):
        return (self.REM << 4) | self.SN

    def mod_for_sym(self, sym):
        """v5 (D53): the modulus in force while `sym` is the committed symbol."""
        b = MOD2_BIT.get(self.MOD2_SEL)
        return self.MOD2 if b is not None and (sym >> b) & 1 else self.MOD

    @property
    def eff_mod(self):
        return self.mod_for_sym(self.COMMITTED)

    def tap_enabled(self, k):
        if k == 0 and self.T0SRC:
            return self.T0E_POL != 0
        return self.T[k] < self.eff_mod

    def fired_at_start(self, ph, mod=None):
        """FIRED when RUN rises (SPEC 3.4): enabled phase taps at or behind the starting phase. v5: enabled
        against the modulus of the symbol committed by the start."""
        mod = self.MOD if mod is None else mod
        f = 0
        for k in range(3):
            if not (k == 0 and self.T0SRC) and self.T[k] < mod and self.T[k] <= ph:
                f |= 1 << k
        return f

    # ---------------------------------------------------------------- v5 direct paths, phase 1
    @property
    def lct_on(self):
        return bool(self.HAS_LCT and self.lct is not None and self.LCT_EN)

    def lct_entry(self, st, d):
        return self.lct.TAB[(st << 1) | d]

    def lct_tx_d(self, tx_bit, q):
        return int(tx_bit == q) if self.LCT_MODE & 1 else tx_bit

    def v5_comb(self, streams, cen0, rpl0):
        """Phase 1 of the direct stream paths (D54, D55) from cycle-t state. streams: the two Stream objects;
        cen0 / rpl0: S0's current capture / replay modes (S1 has neither). Values that depend on this cycle's
        RUN rise or symbol write are finished in commit()."""
        self.v5_idle()
        mode = self.SER_MODE
        if not mode:
            return

        def busy(k):
            return (cen0 or rpl0) if k == 0 else False

        if mode & 1:                                                     # direct TX on STR_SEL
            k = self.STR_SEL
            s = streams[k]
            self.tx_stream = k
            self.tx_ok = int(not s.MODE and not busy(k))
            self.tx_end = int(s.END)
            b = 7 - s.BIDX if s.MSB else s.BIDX
            self.tx_bit = int(bool(s.CV and not s.END and (s.CUR >> b) & 1)) if self.tx_ok else 0
            if self.tx_ok and self.RUN and self.beat:
                lct_tx = self.lct_on and (self.LCT_MODE >> 1) == 0
                if lct_tx:
                    e = self.lct_entry(self.lct_st, self.lct_tx_d(self.tx_bit, self.lct_q))
                    hold = (e >> 5) & 1
                    if not self.tx_end or hold:
                        qn, sym, nst, hold = lct_tx_step(e, self.lct_q, self.tx_bit)
                        self.tx_beat = (0b0011, sym, (nst, qn), bool(not hold and not self.tx_end))
                elif not self.tx_end:
                    self.tx_beat = (0b0001, self.tx_bit, None, True)
                if self.tx_beat is not None:
                    self.auto_adv = self.tx_beat[3]
        if mode & 2:                                                     # direct RX
            k = self.STR_SEL ^ 1 if mode == 3 else self.STR_SEL
            s = streams[k]
            self.rx_stream = k
            rx_ok = bool(s.MODE and not busy(k) and not s.END)
            if rx_ok and self.SNAP_D:
                rbit = self.IN & 1
                if self.lct_on and (self.LCT_MODE >> 1) == 1:
                    d = int(rbit == self.lct_q) if self.LCT_MODE & 1 else rbit
                    nst, out0, _, hold, qop = lct_fields(self.lct_entry(self.lct_st, d))
                    self.rx_lct = (nst, rbit)
                    self.lcterr_ev = bool(qop >> 1)
                    self.rx_we, self.rx_bit = not hold, (rbit if qop & 1 else out0)
                else:
                    self.rx_we, self.rx_bit = True, rbit

    # ---------------------------------------------------------------- phase 1
    def comb(self, lv, rs, fl):
        ph, run = self.PH, self.RUN
        edge = edge_sel(self.EDGE_PIN, self.EDGE_POL, rs, fl)
        e0 = edge_sel(self.T0E_PIN, self.T0E_POL, rs, fl)
        if self.WLO <= self.WHI:
            inwin = self.WLO <= ph <= self.WHI
        else:
            inwin = ph >= self.WLO or ph <= self.WHI
        self.start = bool(edge and self.ARM and not run)
        self.accept = bool(edge and run and self.REN and (not self.WEN or inwin))
        mod = self.eff_mod                                              # v5 MOD2 (D53)
        n = ph + self.INC
        over = n >= mod
        self.nx = ((n - mod) if over else n) & 0xFFFF                  # 16-bit PH (md2_line.v nx[15:0]; MOD2 = 0)
        # hold (SPEC v2 3.2a): stall while tap HTAP would be crossed and the pin is not at HLVL
        self.hold = False
        k = self.HTAP
        if self.HEN and run and not self.accept and k < 3 and not (k == 0 and self.T0SRC) and self.T[k] < mod:
            t = self.T[k]
            want = (t > ph or t <= self.nx) if over else (ph < t <= self.nx)
            lvl = (lv >> self.HPIN) & 1 if self.HPIN < m.N_IN_PINS else 0
            self.hold = bool(want and lvl != self.HLVL)
        self.adv = bool(run and not self.accept and not self.hold)
        self.wrap = self.adv and over
        beat = self.accept if self.FOLLOW else self.wrap
        self.beat = int(beat)
        cur_bits = nxt_bits = 0
        miss = False
        tap = [0, 0, 0]
        for k in range(3):
            if k == 0 and self.T0SRC:
                en = self.T0E_POL != 0
                cross = bool(run and e0)
                nxt = cross and beat
            else:
                t = self.T[k]
                en = t < mod
                if over:
                    cross = self.adv and en and (t > ph or t <= self.nx)
                else:
                    cross = self.adv and en and (ph < t <= self.nx)
                nxt = cross and beat and over and t <= self.nx
            cur = cross and not nxt
            fired_k = (self.FIRED >> k) & 1
            tap[k] = int((cur and not fired_k) or nxt)
            cur_bits |= int(cur) << k
            nxt_bits |= int(nxt) << k
            if beat and en and not fired_k and not cur and not (k == 0 and self.T0SRC and self.FIRST):
                miss = True
        self.tap = tap
        self.tapmiss_ev = bool(miss and not self.TMMASK)                # v5 TMMASK (D52)
        self.fired_next = nxt_bits if beat else (self.FIRED | cur_bits)
        # capture into the working bits
        pa = (lv >> self.PINA) & 1 if self.PINA < m.N_IN_PINS else 0
        pb = (lv >> self.PINB) & 1 if self.PINB < m.N_IN_PINS else 0
        w = self.W
        if tap[0]:
            w = (w & ~0b0001) | pa
        if tap[1]:
            w = (w & ~0b1010) | (pa << 1) | (pb << 3)
        if tap[2]:
            w = (w & ~0b0100) | (pa << 2)
        self.w_next = w
        self.snap = self.beat if self.SNAP == 3 else tap[self.SNAP]

    # ---------------------------------------------------------------- phase 2
    def commit(self, ctl, sym):
        """ctl: L.CTL move value or None. sym: new STAGED value from the winning symbol write, or None."""
        self.run_t = self.RUN
        self.HELD = int(self.hold)
        in1 = self.IN >> 1
        self.PH = self.PRE if (self.start or self.accept) else (self.nx if self.adv else self.PH)
        self.RUN = int(self.RUN or self.start)
        self.ARM = int(self.ARM and not self.start)
        if self.FOLLOW:
            self.SC = 0
            self.SP = 1 if self.beat else (0 if self.wrap else self.SP)
        else:
            self.SP = self.SC if self.beat else self.SP
            self.SC = 1 if self.accept else (0 if self.beat else self.SC)
        if ctl is not None:
            self.RUN, self.ARM, self.REN = ctl & 1, (ctl >> 1) & 1, (ctl >> 2) & 1
        if sym is not None:
            self.STAGED = sym
        if self.beat:
            if self.tx_beat is not None:                                 # v5 direct TX beat (D54, D55)
                mask, low, upd, _ = self.tx_beat
                self.COMMITTED = (self.STAGED & ~mask & 15) | low
                if upd is not None:
                    self.lct_st, self.lct_q = upd
            else:
                self.COMMITTED = self.STAGED
        if self.rx_lct is not None:                                      # v5 LCT RX step (a start overrides)
            self.lct_st, self.lct_q = self.rx_lct
        if self.lcterr_ev:
            self.LCTERR = 1
        self.FIRED = self.fired_next
        if self.beat:
            self.FIRST = 0
        self.fix_fired()
        if self.tapmiss_ev:
            self.TAPMISS = 1
        self.W = self.w_next
        if self.snap:
            self.SN = self.w_next
            self.REM = in1
        self.SNAP_D = int(bool(self.snap))

    def freeze_step(self):
        """A frozen cycle (SPEC v2 12.3): no edge, no advance, so no beat or wrap; md2_line.v still clears SC
        whenever FOLLOW = 1 (cycle-t configuration). Every other line flop holds."""
        if self.FOLLOW:
            self.SC = 0

    def start_commit(self):
        """v5: COMMITTED, LCT state and auto-advance when RUN rises (idempotent: it reads only STAGED and phase 1
        values, so the re-call after a host PHASE/CTL write gives the same result)."""
        st = self.STAGED
        self.lct_st, self.lct_q = 0, st & 1
        self.COMMITTED = st                       # a line start commits the staged symbol (SPEC v2 3.6, D28)
        if self.SER_MODE & 1 and self.tx_ok and not self.tx_end:
            if self.lct_on and (self.LCT_MODE >> 1) == 0:
                q = st & 1
                e = self.lct_entry(0, self.lct_tx_d(self.tx_bit, q))
                qn, sym, nst, hold = lct_tx_step(e, q, self.tx_bit)
                self.COMMITTED = (st & 0b1100) | sym
                self.lct_st, self.lct_q = nst, qn
                self.auto_adv = not hold
            else:
                self.COMMITTED = (st & 0b1110) | self.tx_bit
                self.auto_adv = True

    def fix_fired(self):
        """Apply the RUN-rising rule of SPEC 3.4 (called again after host writes to PHASE or CTL)."""
        if self.RUN and not self.run_t:
            self.start_commit()
            self.FIRED = self.fired_at_start(self.PH, self.eff_mod)
            self.FIRST = 1

    def sym_value(self, op, v):
        if op == "SYM":
            return v & 15
        if op == "DBIT":
            return (self.STAGED & 0xE) | (v & 1)
        return self.STAGED ^ (v & 15)
