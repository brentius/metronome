"""Metronome v5 line-coding tables (LCT) and line/v5 configuration helpers.

Normative semantics: BOTS/PLANS/V5_PLAN_20261207.md sections 2-3 (D52-D55); executable form
sim/reference/metronome2/line.py.  A table is 16 bytes, entry index {state[2:0], d}; table k serves line k
(only lines 0 and 1 have an LCT).  Every builder here returns those 16 bytes, ready for a host write at
``lct_addr(k)``.

Entry byte
    bits 2:0  next state
    bit 3     out0           TX: q_op operand / RX: bit pushed when not push_raw
    bit 4     out1           TX: symbol bit 1 (COMMITTED[1]; e.g. a USB SE0 flag or a MOD2 selector)
    bit 5     hold           TX: do not consume the stream bit (a stuff bit or a second half); RX: push nothing
    bits 7:6  q_op (TX)      0 q := out0, 1 q ^= out0, 2 q := tx_bit, 3 q := ~q
              RX: bit 6 push_raw (push the received bit), bit 7 err (set LRT.STAT.LCTERR)
TX commits symbol {out1, q}; COMMITTED[3:2] keep STAGED.  Input d per LCT_MODE:
    0 TX  d = tx_bit            1 TX  d = (tx_bit == q)
    2 RX  d = rx                3 RX  d = (rx == q)       (q: TX last emitted level / RX last received bit)

Line-coding tables provided (TX / RX):
    USB full speed   NRZI ("0" = transition) + a stuffed 0 after six 1s (also after a final run of six)
    CAN 2.0          a complementary stuff bit after five equal bits (stuff bits count in the next run)
    HDLC             a stuffed 0 after five 1s
    BMC              biphase mark (transition at every bit start, mid-bit transition for a 1)  -- TX only
    NEC IR           envelope: idle / 9 ms leader mark / 4.5 ms space / pulse-distance bits / stop mark,
                     the 1-bit space selected onto MOD2 through out1 (MOD2_SEL = 2)          -- TX only
Reference encoders (``*_wire``) give the expected line bits for each table; they are independent Python
implementations of the protocol rules, not derived from the tables.
"""
from __future__ import annotations

from ._md import M

# ------------------------------------------------------------------------------------------------ constants
LCT_TX, LCT_TX_DIFF, LCT_RX, LCT_RX_DIFF = 0, 1, 2, 3
SER_OFF, SER_TX, SER_RX, SER_DUPLEX = 0, 1, 2, 3
MOD2_OFF, MOD2_BIT0, MOD2_BIT1, MOD2_BIT3 = 0, 1, 2, 3
LCT_LINES = (0, 1)                       # HAS_LCT = line < 2
N_ENTRIES = 16


# ------------------------------------------------------------------------------------------------ entries
def tx_entry(nxt: int, out0: int = 0, out1: int = 0, hold: int = 0, qop: int = 0) -> int:
    """TX entry. q_op: 0 q := out0, 1 q ^= out0, 2 q := tx_bit, 3 q := ~q."""
    assert 0 <= nxt < 8 and 0 <= qop < 4
    return nxt | (out0 & 1) << 3 | (out1 & 1) << 4 | (hold & 1) << 5 | qop << 6


def rx_entry(nxt: int, out0: int = 0, hold: int = 0, raw: int = 0, err: int = 0) -> int:
    """RX entry: unless hold, push out0 (or the received bit when raw); err sets LCTERR."""
    assert 0 <= nxt < 8
    return nxt | (out0 & 1) << 3 | (hold & 1) << 5 | (raw & 1) << 6 | (err & 1) << 7


def table(fn) -> bytes:
    """16-byte table from fn(state, d) -> entry byte, entry index {state, d}."""
    return bytes(fn(st, d) & 0xFF for st in range(8) for d in range(2))


def decode_entry(e: int) -> dict:
    return {"next": e & 7, "out0": (e >> 3) & 1, "out1": (e >> 4) & 1, "hold": (e >> 5) & 1, "qop": e >> 6,
            "raw": (e >> 6) & 1, "err": e >> 7}


# ------------------------------------------------------------------------------------------------ USB full speed
def usb_tx_lct() -> bytes:
    """NRZI with 6-ones stuffing. LCT_MODE 0 (d = tx_bit). States 0..5 count ones; state 6 emits the stuffed 0
    (a transition, hold) -- also as a trailing beat after S.END. Symbol bit 0 is the NRZI level."""
    return table(lambda st, d: tx_entry(0, out0=1, hold=1, qop=1) if st >= 6 else
                 (tx_entry(st + 1, out0=0, qop=1) if d else tx_entry(0, out0=1, qop=1)))


def usb_tx_nostuff_lct() -> bytes:
    """NRZI without stuffing (a deliberately non-conforming encoder, for negative controls)."""
    return table(lambda st, d: tx_entry(0, out0=1 - d, qop=1))


def usb_rx_lct() -> bytes:
    """NRZI decode + destuffing. LCT_MODE 3 (d = rx == q, i.e. 1 = no transition = data 1). After six 1s the next
    bit is dropped; a seventh 1 (no transition) sets LCTERR."""
    return table(lambda st, d: (rx_entry(0, hold=1, err=1) if d else rx_entry(0, hold=1)) if st >= 6 else
                 (rx_entry(st + 1, out0=1) if d else rx_entry(0, out0=0)))


# ------------------------------------------------------------------------------------------------ CAN
def can_tx_lct() -> bytes:
    """Complementary stuff bit after five equal bits. LCT_MODE 1 (d = tx_bit == q). State 0: first bit; states
    1..4 count the run; state 5 emits ~q (hold) and restarts the run at 1 (the stuff bit counts)."""
    return table(lambda st, d: tx_entry(1, qop=2) if st == 0 else (tx_entry(1, hold=1, qop=3) if st >= 5 else
                 (tx_entry(st + 1, qop=2) if d else tx_entry(1, qop=2))))


def can_rx_lct() -> bytes:
    """Destuffing. LCT_MODE 3 (d = rx == q). After five equal bits the next is dropped; a sixth equal bit sets
    LCTERR (a CAN stuff error)."""
    return table(lambda st, d: rx_entry(1, raw=1) if st == 0 else
                 ((rx_entry(1, hold=1, err=1) if d else rx_entry(1, hold=1)) if st >= 5 else
                  (rx_entry(st + 1, raw=1) if d else rx_entry(1, raw=1))))


# ------------------------------------------------------------------------------------------------ HDLC
def hdlc_tx_lct() -> bytes:
    """A stuffed 0 after five 1s. LCT_MODE 0."""
    return table(lambda st, d: tx_entry(0, out0=0, hold=1, qop=0) if st >= 5 else
                 (tx_entry(st + 1, qop=2) if d else tx_entry(0, qop=2)))


def hdlc_rx_lct() -> bytes:
    """Destuffing; a sixth 1 (a flag or an abort inside the body) sets LCTERR. LCT_MODE 2."""
    return table(lambda st, d: ((rx_entry(0, hold=1, err=1) if d else rx_entry(0, hold=1)) if st >= 5 else
                                (rx_entry(st + 1, raw=1) if d else rx_entry(0, raw=1))))


# ------------------------------------------------------------------------------------------------ biphase mark
def bmc_tx_lct() -> bytes:
    """Biphase mark, one beat per half bit. LCT_MODE 0. State 0 toggles (bit start) and remembers the bit in the
    state (2 + d); states 2/3 emit the second half (toggle for a 1) without consuming."""
    return table(lambda st, d: tx_entry(2 + d, qop=3) if st == 0 else
                 (tx_entry(0, out0=st & 1, hold=1, qop=1) if st in (2, 3) else tx_entry(0)))


# ------------------------------------------------------------------------------------------------ NEC IR envelope
NEC_P, NEC_L1, NEC_L0, NEC_S, NEC_S2, NEC_M = range(6)


def nec_tx_lct() -> bytes:
    """NEC pulse-distance envelope (mark = symbol bit 0 = 1). LCT_MODE 0, MOD = one unit (562.5 us), MOD2 = 1.5
    units, MOD2_SEL = 2 (COMMITTED bit 1 = out1).

    The stream carries raw unit bits for the preamble, then one bit per NEC data bit:
        P   idle   d=0: space, stay          d=1: mark, -> L1
        L1  leader d=1: mark, stay           d=0: space, -> L0
        L0  space  d=0: space, stay          d=1: mark (first data mark), -> S
        S   data   d=0: space 1 unit, -> M   d=1: space 1.5 units (out1, hold), -> S2
        S2         space 1.5 units (out1), consume, -> M
        M          mark 1 unit, hold, -> S   (at S.END this is the trailing stop mark)
    Data 0 = mark + 1 unit space (2 units); data 1 = mark + 3 units space (4 units). No core moves.
    """
    def fn(st, d):
        if st == NEC_P:
            return tx_entry(NEC_L1, out0=1) if d else tx_entry(NEC_P, out0=0)
        if st == NEC_L1:
            return tx_entry(NEC_L1, out0=1) if d else tx_entry(NEC_L0, out0=0)
        if st == NEC_L0:
            return tx_entry(NEC_S, out0=1) if d else tx_entry(NEC_L0, out0=0)
        if st == NEC_S:
            return tx_entry(NEC_S2, out0=0, out1=1, hold=1) if d else tx_entry(NEC_M, out0=0)
        if st == NEC_S2:
            return tx_entry(NEC_M, out0=0, out1=1)
        if st == NEC_M:
            return tx_entry(NEC_S, out0=1, hold=1)
        return tx_entry(NEC_P)
    return table(fn)


def nec_stream(address: int, command: int, idle_units: int = 7, extended: bool = False) -> bytes:
    """Stream bytes (LSB first) for nec_tx_lct: idle units, 16 leader-mark units, 8 space units, the first data
    mark, then address, ~address (or the high address byte if extended), command, ~command."""
    bits = [0] * idle_units + [1] * 16 + [0] * 8 + [1]
    a_hi = (address >> 8) & 0xFF if extended else (~address) & 0xFF
    for byte in (address & 0xFF, a_hi, command & 0xFF, (~command) & 0xFF):
        bits += [(byte >> i) & 1 for i in range(8)]
    assert len(bits) % 8 == 0, f"NEC stream is {len(bits)} bits; adjust idle_units"
    return pack_lsb(bits)


# ------------------------------------------------------------------------------------------------ configuration
def v5_byte(mod2_sel: int = 0, ser: int = 0, str_sel: int = 0, lct_en: int = 0, lct_mode: int = 0) -> int:
    """LINE.V5 (offset 0x1F)."""
    return (mod2_sel & 3) | (ser & 3) << 2 | (str_sel & 1) << 4 | (lct_en & 1) << 5 | (lct_mode & 3) << 6


def edge_byte(pin: int, pol: int, wen: int = 0, follow: int = 0) -> int:
    """LINE.EDGE / T0EDGE layout: bits 3:0 pin, 5:4 polarity (0 none, 1 rise, 2 fall, 3 both), bit 6, bit 7."""
    return (pin & 15) | (pol & 3) << 4 | (wen & 1) << 6 | (follow & 1) << 7


def line_cfg(inc=1, mod=8, t0=0xFFFF, t1=0xFFFF, t2=0xFFFF, pre=0, wlo=0, whi=0xFFFF, edge=0x10, t0edge=0,
             tmmask=0, pins=0, snap=3, lut0=0, lut1=0, hold=0, mod2=0, v5=0) -> bytes:
    """The 32-byte LINE block (host offsets 0x00..0x1F), v5 fields included. Disabled taps: 0xFFFF."""
    cfg = bytearray(0x20)
    for off, v in ((0x0, inc), (0x2, mod), (0x4, t0), (0x6, t1), (0x8, t2), (0xA, pre), (0xC, wlo), (0xE, whi),
                   (0x1D, mod2)):
        cfg[off:off + 2] = (v & 0xFFFF).to_bytes(2, "little")
    cfg[0x10] = edge & 0xFF
    cfg[0x11] = (t0edge & 0x7F) | (tmmask & 1) << 7
    cfg[0x12], cfg[0x13] = pins & 0xFF, snap & 3
    cfg[0x14:0x18] = (lut0 & 0xFFFFFFFF).to_bytes(4, "little")
    cfg[0x18:0x1C] = (lut1 & 0xFFFFFFFF).to_bytes(4, "little")
    cfg[0x1C] = hold & 0xFF
    cfg[0x1F] = v5 & 0xFF
    return bytes(cfg)


def lut5(fn) -> int:
    """32-entry table from fn(index) (input LUT index {REM, B1, A2, A1, A0}; output LUT {SEG[1:0], b2, b1, b0})."""
    return sum((fn(i) & 1) << i for i in range(32))


def line_addr(l: int, off: int = 0) -> int:
    return M.HOST_MAP["LINE_BASE"] + M.HOST_STRIDE["LINE"] * l + off


def lct_addr(k: int) -> int:
    assert k in LCT_LINES
    return M.HOST_MAP["LCT_BASE"] + M.HOST_STRIDE["LCT"] * k


def lrt_addr(l: int, off: int = 0) -> int:
    return M.HOST_MAP["LRT_BASE"] + M.HOST_STRIDE["LRT"] * l + off


LRT_CTL, LRT_STAT = 2, 5                     # LRT offsets; STAT bit 0 TAPMISS, bit 1 LCTERR (both W1C)
STAT_TAPMISS, STAT_LCTERR = 0x01, 0x02


def check_table(tab: bytes) -> None:
    """Shape check: 16 entries; every next state stays inside 0..7 (always true by construction)."""
    if len(tab) != N_ENTRIES:
        raise ValueError(f"an LCT has {N_ENTRIES} entries, got {len(tab)}")


# ------------------------------------------------------------------------------------------------ bit helpers
def lsb_bits(data) -> list:
    return [(b >> i) & 1 for b in data for i in range(8)]


def msb_bits(data) -> list:
    return [(b >> (7 - i)) & 1 for b in data for i in range(8)]


def pack_lsb(bits) -> bytes:
    assert len(bits) % 8 == 0
    return bytes(sum(bits[8 * i + j] << j for j in range(8)) for i in range(len(bits) // 8))


def pack_msb(bits) -> bytes:
    assert len(bits) % 8 == 0
    return bytes(sum(bits[8 * i + j] << (7 - j) for j in range(8)) for i in range(len(bits) // 8))


# ------------------------------------------------------------------------------------------------ reference encoders
def usb_wire(bits, q=0) -> list:
    """NRZI ("0" toggles) + a stuffed 0 after six 1s, including after a final run of six."""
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


def stuff_wire(bits, n=5, complement_equal=False) -> list:
    """HDLC (n ones -> stuff 0) or CAN (n equal bits -> stuff the complement, which starts the next run)."""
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


def bmc_wire(bits, q=0) -> list:
    out = []
    for b in bits:
        q ^= 1
        out.append(q)
        q ^= b
        out.append(q)
    return out


# ------------------------------------------------------------------------------------------------ CRCs
def usb_crc16(data) -> int:
    """USB data CRC16 (x^16 + x^15 + x^2 + 1, reflected, init 0xFFFF, inverted). Sent LSB first."""
    reg = 0xFFFF
    for byte in data:
        for i in range(8):
            reg = (reg >> 1) ^ (0xA001 if (reg ^ (byte >> i)) & 1 else 0)
    return reg ^ 0xFFFF


def can_crc15(bits) -> int:
    """CAN CRC-15 (poly 0x4599) over SOF..data, MSB first."""
    reg = 0
    for b in bits:
        top = ((reg >> 14) & 1) ^ b
        reg = (reg << 1) & 0x7FFF
        if top:
            reg ^= 0x4599
    return reg


def hdlc_fcs16(data) -> int:
    """CRC-16/X.25 (HDLC FCS-16): reflected 0x8408, init 0xFFFF, inverted. Sent LSB first."""
    reg = 0xFFFF
    for byte in data:
        reg ^= byte
        for _ in range(8):
            reg = (reg >> 1) ^ 0x8408 if reg & 1 else reg >> 1
    return reg ^ 0xFFFF


TABLES = {"usb_tx": usb_tx_lct, "usb_rx": usb_rx_lct, "usb_tx_nostuff": usb_tx_nostuff_lct,
          "can_tx": can_tx_lct, "can_rx": can_rx_lct, "hdlc_tx": hdlc_tx_lct, "hdlc_rx": hdlc_rx_lct,
          "bmc_tx": bmc_tx_lct, "nec_tx": nec_tx_lct}
