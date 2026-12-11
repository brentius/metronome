#!/usr/bin/env python3
"""Decode Metronome pin captures with the real sigrok-cli and classify the 50-family protocol catalogue.

    python code/tests/sigrok/run_sigrok.py run    --out data/raw/sigrok_20261207/<new dir> [--case uart]
    python code/tests/sigrok/run_sigrok.py report --raw data/raw/sigrok_20261207/<dir> --out data/processed/sigrok_20261207

Family status:
  PASS               sigrok-cli decoded the captured samples and every asserted field matched.
  DECODER_LIMIT      the sigrok decoder cannot fully decode a waveform that is legal for the protocol.
  VECTOR_LIMIT       the captured waveform lacks or inverts something a conforming receiver needs.
  NO_SIGROK_DECODER  libsigrokdecode has no decoder for it (published without decoder, or original).
For the two LIMIT classes the primary check asserts the failing output actually observed.  "Diagnostics" are extra
runs on trimmed or edited copies that demonstrate the cause; they never count towards PASS.

Expected values are written here from the case contracts; no campaign encoder or decoder computes them.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import traceback
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import vcd_export as vx  # noqa: E402

ROOT = vx.ROOT
SIGROK = Path(os.environ.get("SIGROK_CLI", str(Path.home() / "tools" / "sigrok-cli" / "sigrok-cli.exe")))
INPUT = f"vcd:downsample={vx.CYCLE_PS}"          # one sigrok sample per chip cycle (~59.9988 MS/s)
BENIGN_STDERR = ("sr: input/vcd: Suspiciously low", "sr: input/vcd: Suggest higher downsample")
LINE = re.compile(r"^(\d+)-(\d+) ([a-z0-9_\-]+)-\d+: ([^:]+): (.*)$")


# ------------------------------------------------------------------------------------------------ sigrok-cli
class Decoded:
    def __init__(self, rows):
        self.rows = rows                          # (start, end, decoder, class, text)

    def t(self, decoder, *classes):
        return [r[4] for r in self.rows if r[2] == decoder and r[3] in classes]

    def seq(self, decoder, *classes):
        return [(r[3], r[4]) for r in self.rows if r[2] == decoder and r[3] in classes]


def sigrok(vcd: Path, pd: str, log: Path) -> Decoded:
    """Run sigrok-cli on a VCD.  ``{sig}`` in the decoder spec names a VCD signal."""
    spec = re.sub(r"\{(\w+)\}", r"metronome.\1", pd)
    argv = [str(SIGROK), "-i", str(vcd), "-I", INPUT, "-P", spec,
            "--protocol-decoder-ann-class", "--protocol-decoder-samplenum"]
    done = subprocess.run(argv, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=1800)
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(f"argv: {json.dumps(argv)}\nexit: {done.returncode}\n--- stderr\n{done.stderr}--- stdout\n{done.stdout}",
                   encoding="utf-8")
    # sigrok-cli silently falls back to positional channels on a bad name, so any other stderr line is fatal.
    bad = [x for x in done.stderr.splitlines() if x.strip() and not x.startswith(BENIGN_STDERR)]
    if done.returncode or bad:
        raise RuntimeError(f"sigrok-cli exit {done.returncode}: {bad[:5]} (log {log})")
    rows = []
    for line in done.stdout.splitlines():
        m = LINE.match(line)
        if m:
            rows.append((int(m[1]), int(m[2]), m[3], m[4], m[5].rstrip()))
        elif line.strip():
            raise RuntimeError(f"unparsed sigrok output line {line!r} (log {log})")
    return Decoded(rows)


def expect(label, got, want):
    if got != want:
        raise AssertionError(f"{label}: sigrok gave {got!r}, expected {want!r}")


# ------------------------------------------------------------------------------------------------ arithmetic
def bitlist(value, width, lsb=False):
    return [(value >> (i if lsb else width - 1 - i)) & 1 for i in range(width)]


def toint(bits):
    return int("".join(map(str, bits)), 2)


def polymod(bits, poly, degree):
    reg = toint(bits) << degree
    full = (1 << degree) | poly
    while reg.bit_length() > degree:
        reg ^= full << (reg.bit_length() - degree - 1)
    return reg


CAN_HEADER = [0] + bitlist(0x123, 11) + [0, 0, 0] + bitlist(1, 4) + bitlist(0xA5, 8)
CAN_CRC = polymod(CAN_HEADER, 0x4599, 15)


def usb_crc16(data):
    reg = 0xFFFF
    for byte in data:
        for i in range(8):
            reg = (reg >> 1) ^ (0xA001 if (reg ^ (byte >> i)) & 1 else 0)
    return reg ^ 0xFFFF


# ------------------------------------------------------------------------------------------------ checks
def c_uart(d):
    expect("data", d.t("uart", "rx-data"), ["A6", "39"])
    expect("stop bits", len(d.t("uart", "rx-stop")), 2)
    expect("warnings", d.t("uart", "rx-warning", "rx-parity-err"), [])
    return {"bytes": "A6 39"}


def c_spi(d):
    expect("mosi", d.t("spi", "mosi-data"), ["96", "2D"])
    expect("transfer", d.t("spi", "mosi-transfer"), ["96 2D"])
    expect("warnings", d.t("spi", "warning"), [])
    return {"mosi": "96 2D"}


def c_i2c(d):
    got = d.seq("i2c", "start", "repeat-start", "stop", "ack", "nack", "address-read", "address-write",
                "data-read", "data-write", "warning")
    expect("bus events", got, [("start", "Start"), ("address-write", "Write"),
                               ("address-write", "Address write: 50"), ("ack", "ACK"),
                               ("data-write", "Data write: A5"), ("ack", "ACK"), ("stop", "Stop")])
    return {"address": "0x50 W", "data": "A5", "acks": 2}


def c_usb(d):
    crc = f"CRC16: 0x{usb_crc16([0x5A]):04X}"
    expect("sync", d.t("usb_packet", "sync-ok"), ["SYNC: 00000001"])
    expect("pid", d.t("usb_packet", "pid"), ["PID: DATA0"])
    expect("packet", d.t("usb_packet", "packet-data0"), ["DATA0 [ 5A ]"])
    expect("crc", d.t("usb_packet", "crc16-ok"), [crc])
    expect("errors", d.t("usb_packet", "sync-err", "crc16-err", "packet-invalid") + d.t("usb_signalling", "error"), [])
    expect("eop", len(d.t("usb_signalling", "eop")), 1)
    return {"packet": "DATA0 [5A]", "crc16": crc}


def c_jtag(d):
    states = [r[3] for r in d.rows if r[2] == "jtag" and not r[3].startswith("bit")]
    want = (["test-logic-reset"] * 3 + ["run-test/idle", "select-dr-scan", "capture-dr"] + ["shift-dr"] * 32
            + ["exit1-dr", "update-dr"])
    first = states.index("test-logic-reset")
    expect("TAP states", states[first:first + len(want)], want)
    zeros = "0" * 32
    expect("TDI", d.t("jtag", "bitstring-tdi"), [f"DR TDI: {zeros} (0x0), 32 bits"])
    return {"dr_shift": "32 zero bits", "tap_states": len(want)}


def c_ps2(d):
    expect("fields", d.seq("ps2", "start-bit", "word", "parity-ok", "parity-err", "stop-bit"),
           [("start-bit", "Start bit"), ("word", "Data: 5a"), ("parity-ok", "Parity OK"), ("stop-bit", "Stop bit")])
    return {"byte": "5A", "parity": "ok"}


def c_i2s(d):
    expect("words", d.seq("i2s", "left", "right", "warnings"),
           [("left", "Left channel: 00001234"), ("right", "Right channel: 0000abcd")])
    return {"left": "1234", "right": "ABCD"}


def c_dmx(d):
    expect("uart bytes", d.t("uart", "rx-data"), ["00", "00", "7F"])      # first 00 is the break
    expect("fields", d.seq("dmx512", "break", "mab", "startcode", "databyte", "error"),
           [("break", "BREAK"), ("mab", "MARK AFTER BREAK"), ("startcode", "STARTCODE 0"),
            ("databyte", "DATABYTE 1: 127")])
    return {"start_code": 0, "slot1": 127}


def c_lin(d):
    expect("uart bytes", d.t("uart", "rx-data"), ["00", "55", "6A"])
    expect("fields", d.t("lin", "data", "control"), ["Break condition", "Sync", "ID: 2A Parity: 1 (ok)"])
    expect("errors", d.t("lin", "error", "inline_error"), [])
    return {"sync": "55", "id": "0x2A", "pid_parity": "ok"}


def c_mdio(d):
    expect("frame", d.t("mdio", "frame"), ["PRE #32", "ST (Clause 22)", "OP: READ", "PHYAD: 05", "REGAD: 02",
                                           "TA", "DATA: BEEF"])
    expect("decode", d.t("mdio", "decode"), ["READ:  BEEF PHYAD: 05 REGAD: 02"])
    expect("errors", d.t("mdio", "frame-error"), [])
    return {"op": "read", "phy": 5, "reg": 2, "data": "BEEF"}


def c_nec(d):
    expect("fields", d.seq("ir_nec", "agc-pulse", "shortpause", "stop-bit", "repeat-code", "warning"),
           [("agc-pulse", "AGC pulse"), ("shortpause", "Short pause"), ("stop-bit", "Stop bit"),
            ("repeat-code", "Repeat code")])
    return {"frame": "repeat code"}


def c_rc5(d):
    got = d.seq("ir_rc5", "startbit1", "startbit2", "togglebit-0", "togglebit-1", "address", "command")
    expect("classes", [c for c, _ in got], ["startbit1", "startbit2", "togglebit-0", "address", "command"])
    expect("start/toggle", [t for _, t in got[:3]], ["Startbit1: 1", "Startbit2: 1", "Togglebit: 0"])
    expect("address", got[3][1].split(" (")[0], "Address: 5")
    expect("command", got[4][1].split(" (")[0], "Command: 53")
    return {"address": 5, "command": "0x35", "toggle": 0}


def c_sirc(d):
    expect("command", d.t("ir_sirc", "command"), ["Command: 0x15"])
    expect("address", d.t("ir_sirc", "address"), ["Address: 0x1A"])
    expect("warnings", d.t("ir_sirc", "warning"), [])
    return {"command": "0x15", "device": "0x1A"}


def c_ws2812(d):
    expect("pixel", d.t("rgb_led_ws281x", "rgb"), ["#0f30a5"])
    expect("wire components", d.seq("rgb_led_ws281x", "g", "r", "b"), [("g", "30"), ("r", "0f"), ("b", "a5")])
    return {"grb": "30 0F A5"}


def c_ws2801(d):
    expect("pixels", d.t("rgb_led_spi", "rgb"), ["#123456", "#abcdef"])
    return {"pixels": ["#123456", "#abcdef"]}


def c_sd(d):
    got = d.t("sdcard_sd", "field-start", "field-transmission", "field-cmd", "field-arg", "field-crc", "field-end")
    expect("CMD0", got, ["Start bit", "Transmission: host", "Command: GO_IDLE_STATE (0)", "Argument: 0x00000000",
                         "CRC: 0x4a", "End bit"])
    return {"command": 0, "argument": 0, "crc7": "0x4A"}


def c_bridge_uart(d):
    expect("UART in", d.t("uart", "rx-data"), ["A5", "00", "FF", "3C", "51"])
    expect("warnings", d.t("uart", "rx-warning"), [])
    return {"uart_in": "A5 00 FF 3C 51"}


def c_bridge_spi(d):
    expect("SPI out frames", d.t("spi", "mosi-transfer"), ["A5", "00", "FF", "3C"])
    expect("warnings", d.t("spi", "warning"), [])
    return {"spi_out": "A5 00 FF 3C (5th byte 51 dropped by the 4-byte queue)"}


def c_can(d):
    expect("id", d.t("can", "id"), ["Identifier: 291 (0x123)"])
    expect("dlc", d.t("can", "dlc"), ["Data length code: 1"])
    expect("data", d.t("can", "data"), ["Data byte 0: 0xa5"])
    expect("crc", d.t("can", "crc-sequence"), [f"CRC-15 sequence: 0x{CAN_CRC:04x}"])
    expect("ack", d.t("can", "ack-slot"), ["ACK slot: NACK"])
    expect("eof", d.t("can", "eof"), ["End of frame"])
    expect("warnings", d.t("can", "warning"), [])
    return {"id": "0x123", "data": "A5", "crc15": f"0x{CAN_CRC:04x}", "ack": "NACK"}


def c_swd(d):
    expect("request", d.seq("swd", "read", "write", "ack"), [("write", "W AP4"), ("ack", "NOREPLY")])
    return {"request": "W AP4", "ack": "NOREPLY (no target)"}


def c_midi(d):
    expect("uart bytes", d.t("uart", "rx-data"), ["C0", "05"])
    text = d.t("midi", "text-verbose")
    if len(text) != 1 or not text[0].startswith("Channel 1: program change to instrument 6"):
        raise AssertionError(f"midi text {text}")        # sigrok numbers instruments from 1: program 5 -> 6
    return {"message": text[0]}


def c_dali(d):
    expect("raw", d.t("dali", "raw"), ["Startbit: 1", "Raw data: 82", "Raw data: FE"])
    return {"start": 1, "address": "0x82", "data": "0xFE"}


def l_tdm(d):
    stream = [b for x in (0x3C, 0x5A, 0xC3, 0x96) for b in bitlist(x, 8)]
    shifted = [f"{toint(stream[i:i + 8]):02x}" for i in (1, 9, 17)]
    expect("channels (payload shifted by the FS-coincident bit)", d.t("tdm_audio", "ch1", "ch2", "ch3", "ch0"),
           [f"Channel {n + 1}: {v}" for n, v in enumerate(shifted)])
    return {"observed": shifted, "meaning": "bits 1..24 of 3C 5A C3 96"}


def l_microwire(d):
    expect("fields", d.seq("eeprom93xx", "si-data", "warning"),
           [("si-data", "Write word"), ("si-data", "Address: 0x002a"), ("warning", "Not enough word bits")])
    return {"observed": "WRITE addr 0x2A, last data bit dropped"}


def g_microwire(d):
    expect("fields", d.seq("eeprom93xx", "si-data", "warning"),
           [("si-data", "Write word"), ("si-data", "Address: 0x002a"), ("si-data", "Data: 0xa55a")])
    return {"op": "WRITE", "address": "0x2A", "data": "0xA55A"}


def l_qspi(d):
    mosi = [int(x, 16) for x in d.t("spi", "mosi-data")]
    miso = [int(x, 16) for x in d.t("spi", "miso-data")]
    expect("command/address/dummy", mosi[:5], [0x3B, 0x00, 0x12, 0x34, 0xFF])
    payload = []
    for io0, io1 in zip(mosi[5:], miso[5:]):      # recombine the two dual-output lanes outside sigrok
        pairs = [bit for h, l in zip(bitlist(io1, 8), bitlist(io0, 8)) for bit in (h, l)]
        payload += [toint(pairs[:8]), toint(pairs[8:])]
    expect("dual-output payload", bytes(payload).hex(), "deadbeef")
    if "Unknown command: 0x3b" not in d.t("spiflash", "bit"):
        raise AssertionError(f"spiflash unexpectedly handled 0x3B: {d.rows[:12]}")
    return {"command": "3B", "address": "001234", "payload_recombined_here": "DEADBEEF",
            "spiflash": "Unknown command: 0x3b"}


# ------------------------------------------------------------------------------------------------ edits
def _fill(signal, start, stop, level):
    signal[start:stop] = bytes([level]) * len(signal[start:stop])


def _flip(signal, start, stop):
    signal[start:stop] = bytes(1 - v for v in signal[start:stop])


@dataclass
class Ctx:
    sig: dict          # copy of the exported window signals
    off: int           # sample index of the campaign frame
    period: int        # chip cycles per campaign cell

    def cell(self, i):
        return self.off + i * self.period, self.off + (i + 1) * self.period


def e_microwire_cs_hold(c):
    cs = c.sig["cs"]
    fall = cs.rindex(1) + 1
    cs[fall] = 1


# ------------------------------------------------------------------------------------------------ catalogue
@dataclass
class Spec:
    family: str
    status: str
    decodes: list                                  # [(label, pd, check)]
    reason: str = ""
    diagnostics: list = field(default_factory=list)  # [(label, modification, edit, pd, check)]


def one(family, pd, check, status="PASS", reason="", diagnostics=()):
    return Spec(family, status, [("decode", pd, check)], reason, list(diagnostics))


PD_CAN = "can:can_rx={can_rx}:nominal_bitrate=500000"
PD_SWD = "swd:swclk={swclk}:swdio={swdio}"
PD_MIDI = "uart:rx={midi}:baudrate=31250,midi"
PD_DALI = "dali:dali={dali}"
PD_MW = "microwire:cs={cs}:sk={sk}:si={si}:so={so},eeprom93xx:addresssize=6:wordsize=16"
PD_USB = "usb_signalling:dp={dp}:dm={dm}:signalling=low-speed,usb_packet:signalling=low-speed"


def _spi(mode):
    return one("spi", f"spi:clk={{sck}}:mosi={{mosi}}:cs={{cs}}:cpol={mode >> 1}:cpha={mode & 1}", c_spi)


SPECS: dict[str, Spec] = {
    "uart": one("uart", "uart:rx={tx}:baudrate=1000000", c_uart),
    **{f"spi_mode{m}": _spi(m) for m in range(4)},
    "i2c_100k": one("i2c", "i2c:scl={scl}:sda={sda}", c_i2c),
    "i2c_400k": one("i2c", "i2c:scl={scl}:sda={sda}", c_i2c),
    "usb_ls": one("usb_ls", PD_USB, c_usb),
    "jtag": one("jtag", "jtag:tck={tck}:tms={tms}:tdi={tdi}:tdo={tdo}", c_jtag),
    "ps2": one("ps2", "ps2:clk={clk}:data={data}", c_ps2),
    "i2s_philips": one("i2s_philips", "i2s:sck={sck}:ws={ws}:sd={sd}", c_i2s),
    "dmx512_slot": one("dmx512_slot", "uart:rx={dmx}:baudrate=250000:stop_bits=2.0,dmx512", c_dmx),
    "lin_header": one("lin_header", "uart:rx={lin}:baudrate=19200,lin", c_lin),
    "mdio_c22": one("mdio_c22", "mdio:mdc={mdc}:mdio={mdio}", c_mdio),
    "nec_repeat": one("nec_repeat", "ir_nec:ir={ir}:polarity=active-high", c_nec),
    "rc5_manchester": one("rc5_manchester", "ir_rc5:ir={ir}:polarity=active-high", c_rc5),
    "sony_sirc": one("sony_sirc", "ir_sirc:ir={ir}:polarity=active-high", c_sirc),
    "ws2812_pixel": one("ws2812_pixel", "rgb_led_ws281x:din={din}", c_ws2812),
    "ws2801_led_frame": one("ws2801_led_frame", "spi:clk={clk}:mosi={data},rgb_led_spi", c_ws2801),
    "sd_native_cmd0": one("sd_native_cmd0", "sdcard_sd:cmd={cmd}:clk={clk}", c_sd),
    "tdm_pcm_short_frame": one(
        "tdm_pcm_short_frame", "tdm_audio:clock={bclk}:frame={fs}:data={data}:bps=8:channels=4", l_tdm,
        "DECODER_LIMIT", "tdm_audio discards the bit that coincides with frame sync (it only handles data starting "
        "one BCLK after FS); the vector sends the MSB during FS."),
    "microwire_93c46_write": one(
        "microwire_93c46_write", PD_MW, l_microwire, "DECODER_LIMIT",
        "the microwire decoder drops the last bit when CS and SK fall in the same sample.",
        [("cs_held_one_sample", "CS falling edge delayed by one 16.7 ns sample", e_microwire_cs_hold, PD_MW,
          g_microwire)]),
    "qspi_dual_io_fragment": one(
        "qspi_dual_io_fragment", "spi:clk={sck}:mosi={io0}:miso={io1}:cs={cs},spiflash:chip=winbond_w25q80dv", l_qspi,
        "DECODER_LIMIT", "spiflash has no 0x3B dual-output read and there is no QSPI decoder; the spi decoder "
        "returns the two lanes separately and this test recombines them."),
    "can": one("can", PD_CAN, c_can),
    "swd": one("swd", PD_SWD, c_swd),
    "midi_program": one("midi_program", PD_MIDI, c_midi),
    "dali_forward": one("dali_forward", PD_DALI, c_dali),
    vx.BRIDGE: Spec(vx.BRIDGE, "PASS", [("uart_in", "uart:rx={uart_rx}:baudrate=120000", c_bridge_uart),
                                        ("spi_out", "spi:clk={sck}:mosi={mosi}:cs={cs}", c_bridge_spi)]),
}


def _biss_word():
    body = bitlist(0x00A5C3, 24) + [0, 0]
    return toint([1, 0, 1, 0] + body + bitlist(polymod(body, 0x03, 6) ^ 0x3F, 6))


def _rffe_word():
    command = bitlist(0x3, 4) + bitlist(0x5A, 8)
    data = bitlist(0x5A, 8)
    return toint(command + [1 ^ (sum(command) & 1)] + data + [1 ^ (sum(data) & 1)])


# Published protocols without a libsigrokdecode decoder: a raw-bit read with the generic spi decoder.  Framing, CRC
# and latch semantics are NOT checked, so these remain NO_SIGROK_DECODER.
RAW_BITS = {
    "hc595_shift_latch": ("spi:clk={srclk}:mosi={ser}:wordsize=16", 0xC3A5),
    "hub75_row_fragment": ("spi:clk={clk}:mosi={r1}:wordsize=8", 0xA5),
    "ssi_absolute_encoder": ("spi:clk={clk}:mosi={data}:cpol=1:cpha=0:wordsize=26", (1 << 25) | 0x00A5C3),
    "ti_ssi_frame": ("spi:clk={sclk}:mosi={simo}:cpol=0:cpha=1:wordsize=17", 0xB4C1),
    "biss_c_position_fragment": ("spi:clk={ma}:mosi={slo}:cpol=1:cpha=1:wordsize=36", _biss_word()),
    "mipi_rffe_register_write": ("spi:clk={sclk}:mosi={sdata}:wordsize=22", _rffe_word()),
}
PUBLISHED_NO_DECODER = {
    "ethernet_10baset": "no 10BASE-T / Manchester line decoder", "biss_c_position_fragment": "no BiSS decoder",
    "hc595_shift_latch": "no 74HC595 decoder", "hub75_row_fragment": "no HUB75 decoder",
    "mipi_rffe_register_write": "no RFFE decoder", "ssi_absolute_encoder": "no SSI-encoder decoder "
    "(sigrok ssi32 is a different bus)", "ti_ssi_frame": "no TI synchronous-serial decoder",
    "dshot300": "no DShot decoder", "irda_sir": "no IrDA SIR decoder", "sent_fast": "no SENT decoder",
}


def families() -> dict[str, list[str]]:
    """The 50 families: campaign vectors, with the SPI modes and I2C rates grouped."""
    out: dict[str, list[str]] = {}
    for name in vx.campaign.ALL_CASES:
        family = "spi" if name.startswith("spi_mode") else "i2c" if name.startswith("i2c_") else name
        out.setdefault(family, []).append(name)
    return out


# ------------------------------------------------------------------------------------------------ negative controls
def n_set(sig, cells, level):
    def edit(c):
        for i in cells:
            _fill(c.sig[sig], *c.cell(i), level)
    return edit


def n_flip(sig, cells):
    def edit(c):
        for i in cells:
            _flip(c.sig[sig], *c.cell(i))
    return edit


def _can_data_cell():
    """Cell index of the first data bit of 0xA5 in the stuffed CAN stream (after leading recessive idle)."""
    cell = vx.campaign.get_case("can").cells.index(0)
    run, prev = 0, None
    for i, bit in enumerate(CAN_HEADER):
        if i == 19:
            return cell
        cell += 1
        run = run + 1 if bit == prev else 1
        prev = bit
        if run == 5:
            cell, prev, run = cell + 1, 1 - bit, 1
    raise AssertionError("unreachable")


CAN_CELLS = len(vx.campaign.get_case("can").cells)


def n_bridge_mosi(c):
    sck, cs, mosi = c.sig["sck"], c.sig["cs"], c.sig["mosi"]
    frame = cs.index(0, cs.index(1))
    rise = sck.index(1, frame)
    _flip(mosi, rise - 100, rise + 100)


def _neg(case, edit, pd, signature, what, base_edit=None):
    return {"case": case, "edit": edit, "pd": pd, "signature": signature, "what": what, "base_edit": base_edit}


def _has(decoder, cls, text=None):
    def sig(d):
        got = d.t(decoder, cls)
        return (text in got if text else bool(got)), got
    return sig


def _equals(decoder, cls, want):
    return lambda d: (d.t(decoder, cls) == want, d.t(decoder, cls))


def _not_equals(decoder, cls, baseline):
    return lambda d: (d.t(decoder, cls) != baseline, d.t(decoder, cls))


PD_UART = SPECS["uart"].decodes[0][1]
PD_SPI0 = SPECS["spi_mode0"].decodes[0][1]
NEGATIVES = {
    "uart_data_bit": _neg("uart", n_flip("tx", [3]), PD_UART, _equals("uart", "rx-data", ["A7", "39"]),
                          "byte A6 becomes A7"),
    "uart_stop_low": _neg("uart", n_set("tx", [11], 0), PD_UART, _has("uart", "rx-warning", "Frame error"),
                          "framing error reported"),
    "spi_mosi_bit": _neg("spi_mode0", n_flip("mosi", [1, 2]), PD_SPI0, _equals("spi", "mosi-data", ["16", "2D"]),
                         "byte 96 becomes 16"),
    "spi_missing_clock": _neg("spi_mode0", n_set("sck", [2], 0), PD_SPI0,
                              _not_equals("spi", "mosi-data", ["96", "2D"]), "second byte not recovered"),
    "i2c_ack_released": _neg("i2c_100k", n_set("sda", [19, 20], 1), "i2c:scl={scl}:sda={sda}", _has("i2c", "nack"),
                             "NACK reported"),
    "usb_payload_bit": _neg("usb_ls", lambda c: (n_flip("dp", [20])(c), n_flip("dm", [20])(c)), PD_USB,
                            _has("usb_packet", "crc16-err"), "CRC16 error reported"),
    "ps2_parity_bit": _neg("ps2", n_flip("data", [19, 20]), "ps2:clk={clk}:data={data}",
                           _has("ps2", "parity-err"), "parity error reported"),
    "lin_pid_parity": _neg("lin_header", n_flip("lin", range(155, 160)), SPECS["lin_header"].decodes[0][1],
                           lambda d: (any("(bad)" in x for x in d.t("lin", "inline_error")),
                                      d.t("lin", "inline_error")), "PID parity reported bad"),
    "mdio_data_msb": _neg("mdio_c22", n_flip("mdio", [96, 97]), SPECS["mdio_c22"].decodes[0][1],
                          _has("mdio", "frame", "DATA: 3EEF"), "data BEEF becomes 3EEF"),
    "can_data_bit": _neg("can", n_flip("can_rx", [_can_data_cell()]), PD_CAN,
                         _not_equals("can", "data", ["Data byte 0: 0xa5"]), "data byte changes"),
    "bridge_mosi_bit": _neg(vx.BRIDGE, n_bridge_mosi, "spi:clk={sck}:mosi={mosi}:cs={cs}",
                            _equals("spi", "mosi-transfer", ["25", "00", "FF", "3C"]), "first SPI byte A5 becomes 25"),
}
# Corruptions sigrok does NOT flag.  Recorded so nobody relies on these checks.
BLIND_SPOTS = {
    "swd_request_parity": _neg("swd", n_flip("swdio", [18, 19]), PD_SWD,
                               lambda d: (d.seq("swd", "write", "ack", "parity") ==
                                          [("write", "W AP4"), ("ack", "NOREPLY")], d.t("swd", "write", "parity")),
                               "swd ignores request parity"),
    "can_crc_bit": _neg("can", n_flip("can_rx", [CAN_CELLS - 12]), PD_CAN,
                        lambda d: (d.t("can", "warning") == [] and
                                   d.t("can", "crc-sequence") != [f"CRC-15 sequence: 0x{CAN_CRC:04x}"],
                                   d.t("can", "crc-sequence") + d.t("can", "warning")),
                        "can does not verify CRC-15"),
}


# ------------------------------------------------------------------------------------------------ execution
def sha256(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def rel(path: Path, out: Path) -> str:
    return Path(path).relative_to(out).as_posix()


def _ctx(name, window, base_edit=None) -> Ctx:
    sig = {k: bytearray(v) for k, v in window.signals.items()}
    if name == vx.BRIDGE:
        return Ctx(sig, 0, 1)
    meta = vx.campaign.get_case(name)
    ctx = Ctx(sig, window.frame_start - window.start, meta.period)
    if ctx.off < 0:
        raise AssertionError(f"{name}: export window starts after the campaign frame")
    if base_edit:
        base_edit(ctx)
    return ctx


def _attempt(record, fn):
    try:
        record["decoded"] = fn()
        record["ok"] = True
    except Exception as exc:                       # recorded and asserted by the caller / pytest
        record.update(ok=False, error=f"{type(exc).__name__}: {exc}")
    return record


def run_case(name: str, out: str, image: str | None, work: str) -> dict:
    out, work, started = Path(out), Path(work), time.time()
    spec = SPECS.get(name)
    result = {"case": name, "status": spec.status if spec else "NO_SIGROK_DECODER",
              "reason": spec.reason if spec else PUBLISHED_NO_DECODER.get(name, "original/custom protocol"),
              "sources": {}, "negative_controls": {}, "blind_spots": {}}
    try:
        traces = {"model": vx.run_model(name)}
        result["cycles"] = len(traces["model"].uo)
        if image and (spec or name in RAW_BITS):
            traces["rtl"] = vx.run_rtl(Path(image), traces["model"], work)
        for source, trace in traces.items():
            vcd = out / source / f"{name}.vcd"
            window = vx.export(trace, vcd)
            entry = {"vcd": rel(vcd, out), "vcd_sha256": sha256(vcd), "window_cycles": [window.start, window.end],
                     "frame_start": window.frame_start, "decodes": [], "diagnostics": []}
            if source == "rtl":
                vx.save_pins(trace, out / source / f"{name}.pins.bin.gz")
                entry["pins_identical_to_model_cycles"] = result["cycles"]
            result["sources"][source] = entry
            log = out / "logs" / source
            if name in RAW_BITS:
                pd, want = RAW_BITS[name]

                def raw_check(d, want=want):
                    expect("raw word", [int(x, 16) for x in d.t("spi", "mosi-data")], [want])
                    return {"raw_word_hex": f"{want:X}"}
                entry["raw_bit_read"] = _attempt({"pd": pd}, lambda: raw_check(sigrok(vcd, pd, log / f"{name}.raw.log")))
            if not spec:
                continue
            for label, pd, check in spec.decodes:
                path = log / f"{name}.{label}.log"
                entry["decodes"].append(_attempt({"label": label, "pd": pd, "log": rel(path, out)},
                                                 lambda: check(sigrok(vcd, pd, path))))
            for label, change, edit, pd, check in spec.diagnostics:
                ctx = _ctx(name, window)
                edit(ctx)
                variant = out / source / "diagnostics" / f"{name}.{label}.vcd"
                vx.write_vcd(variant, ctx.sig, f"DIAGNOSTIC, not the captured waveform: {change}")
                path = log / f"{name}.{label}.log"
                entry["diagnostics"].append(_attempt(
                    {"label": label, "modification": change, "vcd": rel(variant, out), "pd": pd},
                    lambda: check(sigrok(variant, pd, path))))
        if spec:
            _negatives(name, result, traces, out)
            _untrimmed(name, spec, result, traces, out)
    except Exception:
        result["error"] = traceback.format_exc()
    result["wall_seconds"] = round(time.time() - started, 1)
    return result


def _negatives(name, result, traces, out):
    source = "rtl" if "rtl" in traces else "model"
    window = vx.window(traces[source])
    for table, key in ((NEGATIVES, "negative_controls"), (BLIND_SPOTS, "blind_spots")):
        for label, neg in table.items():
            if neg["case"] != name:
                continue

            def run(neg=neg, label=label):
                base = _ctx(name, window, neg["base_edit"])
                mutated = _ctx(name, window, neg["base_edit"])
                neg["edit"](mutated)
                if mutated.sig == base.sig:
                    raise AssertionError("mutation did not change the waveform")
                seen = {}
                for which, ctx in (("baseline", base), ("mutated", mutated)):
                    vcd = out / source / "negative" / f"{label}.{which}.vcd"
                    vx.write_vcd(vcd, ctx.sig, f"negative control {label} {which}")
                    decoded = sigrok(vcd, neg["pd"], out / "logs" / source / f"neg.{label}.{which}.log")
                    seen[which] = neg["signature"](decoded)
                if key == "negative_controls":
                    if seen["baseline"][0] or not seen["mutated"][0]:
                        raise AssertionError(f"corruption not isolated: baseline {seen['baseline']}, "
                                             f"mutated {seen['mutated']}")
                elif not seen["mutated"][0]:
                    raise AssertionError(f"blind spot no longer holds: {seen['mutated']}")
                return {"baseline": seen["baseline"][1], "mutated": seen["mutated"][1]}
            result[key][label] = _attempt({"what": neg["what"], "source": source}, run)


def _untrimmed(name, spec, result, traces, out):
    """Informational: does the same decode still match on the whole run from reset, without window trimming?"""
    if name == vx.BRIDGE or vx.pinmap(name).lead == "reset" or spec.status != "PASS":
        return
    trace = traces["rtl" if "rtl" in traces else "model"]
    pm = vx.pinmap(name)
    full = vx.Window(0, trace.capture_end, None, {})
    sources = {"uio": vx.resolve_uio(trace, pm.bias), "uo": trace.uo, "uin": trace.stim_uio}
    for sig, (kind, bit) in pm.signals.items():
        full.signals[sig] = bytearray((v >> bit) & 1 for v in sources[kind][:trace.capture_end])
    vcd = out / "untrimmed" / f"{name}.vcd"
    vx.write_vcd(vcd, full.signals, "whole run from reset, no trimming")
    _, pd, check = spec.decodes[0]
    record = _attempt({}, lambda: check(sigrok(vcd, pd, out / "logs" / "untrimmed" / f"{name}.log")))
    result["untrimmed_decode_matches"] = record["ok"]


def failures(result: dict) -> list[str]:
    """Every unmet assertion in one case result (empty means the recorded classification is reproduced)."""
    bad = [result["error"]] if result.get("error") else []
    for source, entry in result["sources"].items():
        for record in entry["decodes"] + entry["diagnostics"] + [entry.get("raw_bit_read", {"ok": True})]:
            if not record["ok"]:
                bad.append(f"{source}/{record.get('label', 'raw_bits')}: {record['error']}")
    for key in ("negative_controls", "blind_spots"):
        bad += [f"{key}/{k}: {v['error']}" for k, v in result[key].items() if not v["ok"]]
    return bad


def run_all(out: Path, cases: list[str] | None = None, rtl: bool = True, workers: int = 10) -> dict:
    out = Path(out).resolve()
    if out.exists() and any(out.iterdir()):
        raise FileExistsError(f"refusing to reuse non-empty output directory {out}")
    out.mkdir(parents=True, exist_ok=True)
    if not SIGROK.is_file():
        raise FileNotFoundError(f"sigrok-cli not found at {SIGROK}")
    version = subprocess.run([str(SIGROK), "--version"], capture_output=True, text=True, check=True).stdout
    build = HERE / "sim_build" / f"{datetime.now(timezone.utc):%Y%m%dT%H%M%S}_{os.getpid()}"
    image = vx.build_rtl(build) if rtl else None
    cases = cases or vx.all_cases()
    manifest = {"started_utc": datetime.now(timezone.utc).isoformat(), "argv": sys.argv, "rtl": rtl,
                "git_head": subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True,
                                           text=True).stdout.strip(),
                "sigrok_version": version, "sigrok_exe_sha256": sha256(SIGROK), "sigrok_input": INPUT,
                "clock_period_ps": vx.CYCLE_PS, "spi_boot_sck": "clk/16", "build_dir": str(build),
                "source_sha256": {p.relative_to(ROOT).as_posix(): sha256(p) for p in _inputs()},
                "cases": {}}
    started = time.time()
    sizes = {n: len(vx.build_scenario(n).steps) for n in cases}
    with ProcessPoolExecutor(max_workers=workers) as pool:
        jobs = {pool.submit(run_case, n, str(out), str(image) if image else None, str(build / "work")): n
                for n in sorted(cases, key=lambda n: -sizes[n])}
        for job in as_completed(jobs):
            result = job.result()
            manifest["cases"][jobs[job]] = result
            bad = failures(result)
            print(f"{'FAIL' if bad else 'ok  '} {jobs[job]:28s} {result['status']:18s} {result['wall_seconds']}s "
                  f"{bad[0][:300] if bad else ''}", flush=True)
            manifest["wall_seconds"] = round(time.time() - started, 1)
            (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    manifest["finished_utc"] = datetime.now(timezone.utc).isoformat()
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


def _inputs():
    from rtl_sources import rtl_files
    files = [HERE / n for n in ("vcd_export.py", "run_sigrok.py", "capture_tb.v", "test_sigrok_decode.py")]
    files += rtl_files(ihp_sram=True)[0]
    files += sorted((ROOT / "sim/reference/metronome2").glob("*.py"))
    files += [ROOT / "code/tests/protocol_campaign" / n for n in ("campaign.py", "extension_cases.py")]
    files += sorted((ROOT / "code/tests/protocol_campaign/cases").glob("*/*/encode.py"))
    files += [ROOT / "code/tests/lockstep_v2" / n for n in ("scenarios.py", "scenarios_v4.py", "rtl_sources.py")]
    files += [ROOT / "code/host2/examples/uart_spi_bridge.mas"]
    return [p for p in files if p.is_file()]


# ------------------------------------------------------------------------------------------------ report
def summarize(manifest: dict) -> dict:
    cases = manifest["cases"]
    table = {}
    for family, vectors in families().items():
        status = {cases[v]["status"] for v in vectors}
        if len(status) != 1:
            raise AssertionError(f"{family}: mixed statuses {status}")
        status = status.pop()
        if any(failures(cases[v]) for v in vectors):
            status = "UNEXPECTED_FAILURE"
        table[family] = {"status": status, "vectors": vectors, "reason": cases[vectors[0]]["reason"],
                         "published": vectors[0] not in _original_names()}
    counts = {}
    for row in table.values():
        counts[row["status"]] = counts.get(row["status"], 0) + 1
    decodable = [n for n, r in cases.items() if r["status"] != "NO_SIGROK_DECODER"]
    return {
        "families_total": len(table), "family_status_counts": counts,
        "published_without_decoder": sum(r["status"] == "NO_SIGROK_DECODER" and r["published"] for r in table.values()),
        "original_without_decoder": sum(r["status"] == "NO_SIGROK_DECODER" and not r["published"]
                                        for r in table.values()),
        "campaign_vectors": sum(len(v) for v in families().values()),
        "model_vcds": sum("model" in r["sources"] for r in cases.values()),
        "rtl_vcds": sum("rtl" in r["sources"] for r in cases.values()),
        "rtl_cycles_identical_to_model": sum(r["sources"]["rtl"]["pins_identical_to_model_cycles"]
                                             for r in cases.values() if "rtl" in r["sources"]),
        "decoder_backed_vectors_incl_bridge": len(decodable),
        "negative_controls_passed": sum(v["ok"] for r in cases.values() for v in r["negative_controls"].values()),
        "negative_controls_total": sum(len(r["negative_controls"]) for r in cases.values()),
        "blind_spots_confirmed": sum(v["ok"] for r in cases.values() for v in r["blind_spots"].values()),
        "raw_bit_reads_passed": sum(e["raw_bit_read"]["ok"] for r in cases.values()
                                    for s, e in r["sources"].items() if s == "model" and "raw_bit_read" in e),
        "untrimmed_decode_also_matches": sorted(n for n, r in cases.items() if r.get("untrimmed_decode_matches")),
        "untrimmed_decode_differs": sorted(n for n, r in cases.items() if r.get("untrimmed_decode_matches") is False),
        "failures": {n: failures(r) for n, r in cases.items() if failures(r)},
        "families": table,
    }


def _original_names():
    return {"custom_hdlc", "custom_diffman",
            *[n for n, p in vx.campaign.EXTENDED_CASES.items() if p.parent.name == "original"]}


def write_report(raw: Path, out: Path) -> None:
    raw, out = Path(raw).resolve(), Path(out).resolve()
    manifest = json.loads((raw / "manifest.json").read_text(encoding="utf-8"))
    s = summarize(manifest)
    cases = manifest["cases"]
    provenance = raw.parent / "tool_provenance.json"
    tool = json.loads(provenance.read_text(encoding="utf-8-sig")) if provenance.is_file() else {}
    try:
        raw_label = raw.relative_to(ROOT).as_posix()
    except ValueError:
        raw_label = str(raw)
    s["raw_dir"] = raw_label
    s["sigrok_exe_sha256"] = manifest["sigrok_exe_sha256"]
    out.mkdir(parents=True, exist_ok=True)
    (out / "summary.json").write_text(json.dumps(s, indent=2) + "\n", encoding="utf-8")

    used = next((i for i in tool.get("installers", []) if i["outcome"].startswith("USED")), {})
    counts = s["family_status_counts"]
    lines = [
        "# sigrok-cli independent decoding of Metronome pin traces", "",
        "Evidence class: **RTL-simulated** (Icarus, IHP behavioural SRAM) and cycle-model simulated. Nothing here is "
        "measured on hardware, and nothing is gate-level or timing evidence.", "",
        f"- Raw run: `{raw_label}` ({manifest['started_utc']} to {manifest.get('finished_utc')}, git HEAD "
        f"`{manifest['git_head'][:7]}` plus uncommitted work; input hashes in `manifest.json`)",
        f"- `{manifest['sigrok_version'].splitlines()[0]}`, i686 build; `sigrok-cli.exe` SHA-256 "
        f"`{manifest['sigrok_exe_sha256']}`",
        f"- Installer: {used.get('url')} SHA-256 `{used.get('sha256')}` (unsigned nightly). The x86_64 nightly and "
        "0.7.2 installers in the brief installed but would not start (no 64-bit MSVCR100.dll; see "
        "`tool_provenance.json`).",
        f"- 60 MHz clock, {manifest['clock_period_ps']} ps per cycle, SPI boot at SCK = clk/16, sigrok input "
        f"`-I {manifest['sigrok_input']}` (one sample per cycle)",
        "", "## Result over the 50 protocol families", "", "| Status | Families |", "|---|---|",
        *[f"| {k} | {v} |" for k, v in sorted(counts.items())],
        "",
        f"NO_SIGROK_DECODER = {s['published_without_decoder']} published interfaces without a libsigrokdecode "
        f"decoder + {s['original_without_decoder']} original protocols.", "",
        f"- Model VCDs: {s['model_vcds']} (all {s['campaign_vectors']} campaign vectors plus `uart_spi_bridge`)",
        f"- RTL VCDs: {s['rtl_vcds']}; RTL outputs identical to the cycle model on all "
        f"{s['rtl_cycles_identical_to_model']:,} replayed cycles",
        f"- Negative controls detected by sigrok: {s['negative_controls_passed']}/{s['negative_controls_total']}",
        f"- Raw-bit reads (generic `spi`, not counted as PASS): {s['raw_bit_reads_passed']}/{len(RAW_BITS)}",
        "", "## Decoder-backed vectors", "",
        "| Vector | Status | RTL | `-P` decoder stack | Decoded on captured samples |", "|---|---|---|---|---|",
    ]
    for name, spec in SPECS.items():
        r = cases[name]
        source = "rtl" if "rtl" in r["sources"] else "model"
        decodes = r["sources"].get(source, {}).get("decodes", [])
        text = "; ".join(json.dumps(d.get("decoded", d.get("error"))) for d in decodes).replace("|", "\\|")
        pds = "<br>".join(f"`{pd}`" for _, pd, _ in spec.decodes)
        lines.append(f"| {name} | {r['status'] if not failures(r) else 'UNEXPECTED_FAILURE'} | "
                     f"{'yes' if 'rtl' in r['sources'] else 'no'} | {pds} | {text} |")
    lines += ["", "In `-P` strings `{name}` stands for VCD channel `metronome.name`.", "",
              "## Limits and what causes them", ""]
    for name, spec in SPECS.items():
        if spec.status == "PASS":
            continue
        lines.append(f"- **{name}** ({spec.status}): {spec.reason}")
        source = "rtl" if "rtl" in cases[name]["sources"] else "model"
        for d in cases[name]["sources"][source]["diagnostics"]:
            lines.append(f"  - Diagnostic ({d['modification']}): `{json.dumps(d.get('decoded', d.get('error')))}`")
    lines += ["", "## Published interfaces without a decoder", "",
              *[f"- `{n}`: {why}" + (" (raw bits read back with `spi`)" if n in RAW_BITS else "")
                for n, why in PUBLISHED_NO_DECODER.items()],
              "", "Original protocols: " + ", ".join(f"`{n}`" for n in sorted(_original_names())) + ".",
              "", "The brief's `onewire` and `wiegand` examples are not in the 50-family campaign catalogue, so there "
              "is nothing to decode for them.",
              "", "## Negative controls", "", "| Control | Corruption seen by sigrok | Mutated output |", "|---|---|---|"]
    for r in cases.values():
        for label, v in r["negative_controls"].items():
            lines.append(f"| {label} | {v['what'] if v['ok'] else 'NOT DETECTED'} | "
                         f"`{json.dumps(v.get('decoded', {}).get('mutated'))}` |")
    lines += ["", "Corruptions sigrok does **not** flag:"]
    for r in cases.values():
        for label, v in r["blind_spots"].items():
            lines.append(f"- {label}: {v['what']}")
    lines += [
        "", "## Caveats", "",
        "- Each VCD window ends before the host read-back and, for most protocols, starts at the first bus-idle sample "
        "after the capture start (rules in `vcd_export.py`). This drops the pre-program state, in which configured "
        "outputs drive 0. On the untrimmed run from reset the same decode still matches for "
        f"{len(s['untrimmed_decode_also_matches'])} vectors and differs for: "
        f"{', '.join(s['untrimmed_decode_differs']) or 'none'}.",
        "- `dmx512_slot` and `lin_header` are exported from reset with an assumed idle pull-up on the "
        "undriven pin. The break sigrok sees for DMX and LIN therefore includes the pre-program low and is much longer "
        "than the programmed break: break length is not verified.",
        "- `lin_header` and `ws2812_pixel` runs are extended by 80,000 and 6,000 simulated idle cycles so the decoders "
        "flush their last field.",
        "- sigrok checks little timing. It does not verify setup/hold, rise times, I2C or CAN timing limits, or CRC-15, "
        "SD CRC-7 or SWD parity. CRC values are compared by the test where sigrok prints them.",
        "- These are replayed, precomposed frames: ACKs and responses are part of the waveform, not a peer's.",
        "- The RTL testbench replays inputs recorded from the model run; per-cycle output equality makes the loopback "
        "equivalent, but it is not an independent peer.",
        "",
    ]
    if s["failures"]:
        lines += ["## UNEXPECTED FAILURES", "", "```", json.dumps(s["failures"], indent=2), "```", ""]
    (out / "report.md").write_text("\n".join(lines), encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    run = sub.add_parser("run")
    run.add_argument("--out", type=Path, required=True)
    run.add_argument("--case", action="append")
    run.add_argument("--no-rtl", action="store_true")
    run.add_argument("--workers", type=int, default=10)
    rep = sub.add_parser("report")
    rep.add_argument("--raw", type=Path, required=True)
    rep.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    if args.command == "report":
        write_report(args.raw, args.out)
        return 0
    manifest = run_all(args.out, args.case, not args.no_rtl, args.workers)
    bad = {n: failures(r) for n, r in manifest["cases"].items() if failures(r)}
    print(json.dumps({"cases": len(manifest["cases"]), "failed": sorted(bad), "wall_s": manifest["wall_seconds"]}))
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
