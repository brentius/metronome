"""Learn Manchester cell timing and polarity from a known P5 training byte.

The peer idles low, sends 0x96 MSB first with (bit, complement) half-cells,
then returns low. It may invert the entire waveform, idle included. There
are 12 edges spanning 16 half-cells. The first edge identifies polarity.
Every interior run must match its expected one- or two-half-cell duration
within 14 clocks, using the first interval as the coarse estimate.

Sum the 11 captured intervals and set INC=8, MOD=sum, T1=floor(sum/2).
Line 0 then sends a fresh byte on O8 using a pin table and a beat thread.
O9 marks the eight active cells. HOST.OUT reports 1 after the reply, 2 for
invalid timing or 3 for incomplete capture. RESULT holds little-endian MOD
and the inversion bit on success. All of this runs on-chip after image load.
"""

from .fw_stage1 import DBG
from metronome2_tools.image import line_addr

RESULT = 0x710
RUNS = (1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1)
RUN_TOLERANCE = 14
INPUT_MASK = 1 << 5


def source(reply: int) -> str:
    if not isinstance(reply, int) or not 0 <= reply <= 255:
        raise ValueError("Manchester reply must be a byte value")

    long_runs = sum((duration == 2) << i for i, duration in enumerate(RUNS))
    # The 32-clock initial period gives the static checker a lower bound.
    # Even the shortest accepted training spans at least 308 clocks, so the
    # measured bit period used by the transmitter is at least 38.5 clocks.
    code = [
        ".clock 60e6",
        ".stream 0", "    mode rx", "    start 0", f"    len {4 * (1 + len(RUNS))}", ".end",
        # Disable T0/T2 across both the placeholder and every learned MOD.
        ".line 0", "    inc 8", "    mod 256", "    taps 65535 128 65535", ".end",
        ".out O8", "    line 0", "    sel 0 1 0", "    lut b1 & (b0 ^ (seg & 1))", ".end",
        ".out O9", "    line 0", "    sel 1 0 0", "    lut b0", ".end",
        ".thread 0", "    core 0", "    line 0", "    trigger ALWAYS", "    start main", ".end",
        ".thread 1", "    core 1", "    line 0", "    trigger L0.BEAT", "    start tx", ".end",
        ".budget thread 1 cycles 32",
        ".core 0",
    ]

    def emit(*instructions):
        code.extend(line if line.endswith(":") else "        " + line for line in instructions)

    def address(port, addr):
        emit(f"#{addr & 255} -> {port}.AL", f"#{addr >> 8} -> {port}.AH")

    def read(label, dest):
        emit(f"{label}:", f"pause goto {label} ifnot P0.RDY", f"P0.D -> {dest}, ZERO -> P0.R")

    emit("main:")
    address("CW", DBG + 8)
    emit(f"#{INPUT_MASK} -> CW.D", f"#{(DBG + 2) & 255} -> CW.AL", "#1 -> CW.D",
         "ZERO -> CNT0.LO", "#64 -> CNT0.HI",
         "capture:", "goto captured if S0.END", "ZERO -> CNT0.DEC",
         "pause goto capture ifnot CNT0.Z", "goto timeout",
         "captured:", f"#{(DBG + 2) & 255} -> CW.AL", "ZERO -> CW.D",
         "nop", "#1 -> S0.CTL")
    address("P0", 0)
    read("polarity", "ACC.LD")
    emit(f"#{INPUT_MASK} -> ACC.AND", "when ACC.Z ? #0 -> FLAGS.SET",
         "#4 -> P0.AL",
         f"#{long_runs & 255} -> SH0.LD", f"#{long_runs >> 8} -> SH1.LD",
         f"#{len(RUNS)} -> CNT0.LO", "ZERO -> CNT0.HI")

    # A record holds DC in bits 31:13. Mask off pin bits, require DC < 256
    # and shift bytes 1 and 2 down by five to obtain the run length.
    read("skip_pin_byte", "R2")
    read("run_lo", "ACC.LD")
    emit("#224 -> ACC.AND", "ACC -> LF0.B0")
    read("run_mid", "ACC.LD")
    emit("ACC -> LF0.B1", "#224 -> ACC.AND", "goto bad ifnot ACC.Z")
    read("run_hi", "ACC.LD")
    emit("goto bad ifnot ACC.Z",
         *["ZERO -> LF0.ST"] * 5,
         "LF0.B0 -> R2, goto compare if F2",
         "R2 -> ACC.LD", "#28 -> ACC.CMP", "goto bad ifnot ACC.C",
         "#121 -> ACC.CMP", "goto bad if ACC.C",
         "R2 -> R0, #2 -> FLAGS.SET",
         "compare:", "SH0.O -> ACC.LD",
         "R0 -> ACC.LD, goto subtract if ACC.Z",
         "R0 -> ACC.ADD",
         "subtract:", "ACC -> R1", "R2 -> ACC.SUB", "goto tolerance if ACC.C",
         "R2 -> ACC.LD", "R1 -> ACC.SUB",
         "tolerance:", f"#{RUN_TOLERANCE + 1} -> ACC.CMP", "goto bad if ACC.C",
         "LF1.B0 -> ACC.LD", "R2 -> ACC.ADD",
         "when ACC.C ACC -> LF1.B0, LF1.B1 -> ACC.LD, ? #1 -> FLAGS.SET",
         "when F1 ? #1 -> ACC.ADD, #1 -> FLAGS.CLR", "ACC -> LF1.B1",
         "SH1.O -> SH0.SH, ZERO -> SH1.SH, ZERO -> CNT0.DEC",
         "goto skip_pin_byte ifnot CNT0.Z")

    # Save the span before halving it for T1. The line stays stopped until
    # both bytewise config writes have settled.
    address("P0", RESULT)
    emit("LF1.B0 -> P0.W", "LF1.B1 -> P0.W", "when F0 ? #1 -> P0.W, ! ZERO -> P0.W")
    address("CW", line_addr(0, "MOD"))
    emit("LF1.B0 -> CW.D", "nop", "LF1.B1 -> CW.D", "ZERO -> LF1.ST")
    address("CW", line_addr(0, "T1"))
    emit("LF1.B0 -> CW.D", "nop", "LF1.B1 -> CW.D",
         "#16 -> SH0.CFG",
         f"#{reply} -> SH0.LD", f"when F0 ? #{reply ^ 255} -> SH0.LD",
         "#1 -> L0.CTL",
         "SH0.O -> ACC.LD", "#2 -> ACC.OR", "ACC -> L.SYM, ZERO -> SH0.SH",
         "ZERO -> T.STOP pause goto main",
         "bad:", "#2 -> HOST.OUT", "ZERO -> T.STOP pause goto main",
         "timeout:", f"#{(DBG + 2) & 255} -> CW.AL", "ZERO -> CW.D",
         "nop", "#1 -> S0.CTL",
         "#3 -> HOST.OUT", "ZERO -> T.STOP pause goto main")
    # Core 0 stages the first bit three instructions after starting the line,
    # before its first boundary (at least 38 clocks later). The first beat
    # commits that bit and triggers core 1 to stage the next one.
    code.append(".core 1")
    emit("tx:", "goto tx_end if SH0.DONE",
         "SH0.O -> ACC.LD", "#2 -> ACC.OR", "ACC -> L.SYM, ZERO -> SH0.SH pause goto tx",
         "tx_end:", "ZERO -> L.SYM pause goto tx_done",
         "tx_done:", "#1 -> HOST.OUT, ZERO -> L0.CTL", "ZERO -> T.STOP pause goto tx")
    return "\n".join(code) + "\n"
