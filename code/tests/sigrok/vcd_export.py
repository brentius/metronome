"""Capture Metronome pin traces (cycle model and full-chip Icarus RTL) and export IEEE 1364 VCD for sigrok.

Everything here only reads the campaign, lockstep and reference-model sources.

* Every scenario is booted over the real SPI host pins with SCK = clk/16 (Scn half period forced to 8).
* One sample per 60 MHz chip cycle (16667 ps).  RTL pins are sampled 8000 ps after each rising edge, as in
  protocol_campaign/campaign_tb.py.  Sub-cycle behaviour is not represented.
* uio wires are resolved as uio_out when uio_oe=1, 1 when released and pulled (campaign ``pullups`` mask, plus the
  explicit idle bias in PINMAP for the UART-framed buses), otherwise 0.
* The exported window ends before the host read-back.  Its start is set per protocol by ``lead``:
    idle    - first cycle at/after the campaign capture start where every listed signal is at its bus-idle level
              (drops the pre-program state, where configured outputs drive symbol 0);
    capture - the campaign capture start (used where the pre-program state already is the protocol idle);
    reset   - cycle 0, including reset, configuration and program load.
* ``tail`` appends real simulated idle cycles for decoders that only flush after a long quiet period.
"""
from __future__ import annotations

import gzip
import os
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
for _p in ("sim/reference", "code/tests/lockstep_v2", "code/tests/protocol_campaign", "code/host2"):
    if str(ROOT / _p) not in sys.path:
        sys.path.insert(0, str(ROOT / _p))

import scenarios  # noqa: E402

# Real SPI boot at clk/16: Scn(name, half=2, pins_hi=0) -> half=8 (patched in memory only).
scenarios.Scn.__init__.__defaults__ = (8, 0)

import campaign  # noqa: E402
from metronome2.chip import Chip  # noqa: E402

CYCLE_PS = 16667
BRIDGE = "uart_spi_bridge"
OSS = Path(os.environ.get("OSS_CAD_SUITE", str(Path.home() / "tools" / "oss-cad-suite")))


@dataclass(frozen=True)
class PinMap:
    signals: dict                                  # vcd name -> ("uio"|"uo"|"uin", bit)
    idle: dict = field(default_factory=dict)       # vcd name -> bus-idle level
    lead: str = "idle"                             # idle | capture | reset
    bias: int = 0                                  # extra uio pull-up mask while released
    tail: int = 0                                  # extra cycles simulated after the run (chip keeps running)


def _uio(*names, **kw) -> PinMap:
    """Signals on campaign outputs O0.. (uio[0..3]), listed in bit order; None skips a bit."""
    return PinMap({n: ("uio", i) for i, n in enumerate(names) if n}, **kw)


def _envelope(name) -> PinMap:
    return _uio(name, idle={name: 0}, lead="capture")


PINMAP: dict[str, PinMap] = {
    "uart": _uio("tx", idle={"tx": 1}),
    "spi_mode0": _uio("sck", "mosi", "cs", idle={"sck": 0, "cs": 1}),
    "spi_mode1": _uio("sck", "mosi", "cs", idle={"sck": 0, "cs": 1}),
    "spi_mode2": _uio("sck", "mosi", "cs", idle={"sck": 1, "cs": 1}),
    "spi_mode3": _uio("sck", "mosi", "cs", idle={"sck": 1, "cs": 1}),
    "i2c_100k": _uio("scl", "sda", idle={"scl": 1, "sda": 1}),
    "i2c_400k": _uio("scl", "sda", idle={"scl": 1, "sda": 1}),
    "usb_ls": _uio("dm", "dp", idle={"dm": 1, "dp": 0}),
    "ethernet_10baset": _uio("txd_p", "txd_n", lead="capture"),
    "jtag": _uio("tck", "tms", "tdi", "tdo", lead="capture"),     # O3 is driven 0; there is no target TDO
    "swd": _uio("swclk", "swdio", None, "swdio_drive", lead="capture"),
    "ps2": _uio("clk", "data", idle={"clk": 1, "data": 1}),
    "can": _uio("can_rx", idle={"can_rx": 1}),
    "custom_hdlc": _uio("line", idle={"line": 1}),
    "custom_diffman": _uio("line_p", "line_n", lead="capture"),
    "biss_c_position_fragment": _uio("ma", "slo", idle={"ma": 1, "slo": 1}),
    "hc595_shift_latch": _uio("ser", "srclk", "rclk", "oe_n", idle={"oe_n": 1}),
    "hub75_row_fragment": _uio("clk", "lat", "oe_n", "r1", idle={"oe_n": 1}),
    "i2s_philips": _uio("sck", "ws", "sd", idle={"ws": 1}),
    "microwire_93c46_write": _uio("cs", "sk", "si", "so", lead="capture"),
    "mipi_rffe_register_write": _uio("sclk", "sdata", lead="capture"),
    "qspi_dual_io_fragment": _uio("sck", "cs", "io0", "io1", idle={"sck": 0, "cs": 1}),
    "sd_native_cmd0": _uio("clk", "cmd", idle={"cmd": 1}),
    "ssi_absolute_encoder": _uio("clk", "data", idle={"clk": 1, "data": 1}),
    "tdm_pcm_short_frame": _uio("bclk", "fs", "data", lead="capture"),
    "ti_ssi_frame": _uio("sclk", "fs", "simo", "somi", lead="capture"),
    "ws2801_led_frame": _uio("clk", "data", lead="capture"),
    "dali_forward": _uio("dali", idle={"dali": 1}),
    "dmx512_slot": _uio("dmx", lead="reset", bias=1),
    "dshot300": _envelope("dshot"),
    "irda_sir": _envelope("ir"),
    "lin_header": _uio("lin", lead="reset", bias=1, tail=80000),   # sigrok lin flushes after 2 idle frames
    "mdio_c22": _uio("mdc", "mdio", idle={"mdio": 1}),
    "midi_program": _uio("midi", idle={"midi": 1}),
    "nec_repeat": _envelope("ir"),
    "rc5_manchester": _envelope("ir"),
    "sent_fast": _uio("sent", lead="capture"),
    "sony_sirc": _envelope("ir"),
    "ws2812_pixel": _uio("din", idle={"din": 0}, lead="capture", tail=6000),   # >=50 us low latches
    BRIDGE: PinMap({"uart_rx": ("uin", 0), "sck": ("uo", 2), "mosi": ("uo", 3), "cs": ("uo", 4)}, lead="capture"),
}


def pinmap(name: str) -> PinMap:
    if name in PINMAP:
        return PINMAP[name]
    # Original protocols without a libsigrokdecode decoder: export the four campaign outputs unnamed by role.
    return _uio("o0", "o1", "o2", "o3", lead="capture")


def all_cases() -> list[str]:
    return [*campaign.ALL_CASES, BRIDGE]


def build_scenario(name: str):
    if name != BRIDGE:
        s = campaign.build(name)
        tail = pinmap(name).tail
        if tail:
            s.idle(tail)
            s.campaign_end = s.campaign["capture_end"] = len(s.steps)
        return s
    import scenarios_v4
    s = scenarios_v4.DIRECTED_V4["v4_uart_spi_bridge"]()
    live = [t for t, step in enumerate(s.steps) if callable(step[2])]
    s.campaign_start, s.campaign_end = live[0], live[-1] + 1
    return s


@dataclass
class Trace:
    """Per-cycle pins of one run.  stim_* are the inputs applied; uo/uio/oe the outputs observed."""
    name: str
    source: str                 # "model" or "rtl"
    stim_ui: bytes
    stim_uio: bytes
    stim_rst: bytes
    uo: bytes
    uio: bytes
    oe: bytes
    capture_start: int
    capture_end: int
    pullups: int = 0
    expected_wave: bytes = b""  # campaign expectation (used only to locate the frame for negative controls)


def run_model(name: str) -> Trace:
    s = build_scenario(name)
    model = Chip()
    n = len(s.steps)
    ui_b, uio_b, rst_b = bytearray(n), bytearray(n), bytearray(n)
    uo, uo2, oe = bytearray(n), bytearray(n), bytearray(n)
    outs = (0, 0, 0)
    for t, (ui, hi, uio, rst) in enumerate(s.steps):
        uio = uio(t, outs) if callable(uio) else uio
        hi = hi(t, outs) if callable(hi) else hi
        ui = (ui & 7) | (hi & 248)
        outs = tuple(model.step(ui, uio & 255, rst))
        ui_b[t], uio_b[t], rst_b[t] = ui, uio & 255, rst
        uo[t], uo2[t], oe[t] = outs
    if getattr(s, "check", None):
        s.check(model)
    warn = {"tapmiss": sum(x.TAPMISS for x in model.lines), "late": sum(x.LATE for x in model.threads),
            "overrun": sum(x.OVR for x in model.threads), "starved": sum(x.STARVED for x in model.mem.streams),
            "conflict": model.ctrl.CONFLICT, "memhaz": model.ctrl.MEMHAZ, "cwovr": model.ctrl.CWOVR}
    if any(warn.values()):
        raise AssertionError(f"{name}: cycle-model runtime warnings {warn}")
    pulls, wave = 0, b""
    if name != BRIDGE:
        meta = s.campaign
        pulls = meta["pullups"]
        wave = bytes(w & meta["pins_mask"] for w in meta["expected_words"] for _ in range(meta["cell_cycles"]))
    return Trace(name, "model", bytes(ui_b), bytes(uio_b), bytes(rst_b), bytes(uo), bytes(uo2), bytes(oe),
                 s.campaign_start, s.campaign_end, pulls, wave)


# ------------------------------------------------------------------------------------------------ RTL capture
def tool_env() -> dict:
    env = dict(os.environ)
    env["PATH"] = os.pathsep.join([str(OSS / "bin"), str(OSS / "lib"), env.get("PATH", "")])
    env["VERILATOR_ROOT"] = str(OSS / "share" / "verilator")
    return env


def build_rtl(build_dir: Path) -> Path:
    """Compile the full chip (IHP behavioural SRAM) with capture_tb.v into build_dir; returns the vvp image."""
    from rtl_sources import SRC, rtl_files
    build_dir.mkdir(parents=True, exist_ok=True)
    sources, defines = rtl_files(ihp_sram=True)
    defines.pop("COCOTB_SIM", None)
    image = build_dir / "capture.vvp"
    cmd = [str(OSS / "bin" / "iverilog.exe"), "-g2012", "-o", str(image), "-s", "sigrok_capture_tb", f"-I{SRC}",
           *[f"-D{k}={v}" for k, v in defines.items()], *[str(p) for p in sources], str(HERE / "capture_tb.v")]
    done = subprocess.run(cmd, env=tool_env(), capture_output=True, text=True)
    (build_dir / "compile.log").write_text(" ".join(cmd) + "\n" + done.stdout + done.stderr)
    if done.returncode:
        raise RuntimeError(f"iverilog failed:\n{done.stdout}{done.stderr}")
    return image


def run_rtl(image: Path, model: Trace, work: Path) -> Trace:
    """Replay the model run's input pins into the RTL and require identical outputs on every cycle.

    The replayed uio inputs include any loopback computed from model outputs; the per-cycle equality below makes
    that identical to loopback from the RTL outputs.
    """
    work.mkdir(parents=True, exist_ok=True)
    stim, out = work / f"{model.name}.stim.txt", work / f"{model.name}.rtl_out.txt"
    n = len(model.uo)
    with stim.open("w", newline="\n") as f:
        start = 0
        for t in range(1, n + 1):
            if t == n or (model.stim_ui[t], model.stim_uio[t], model.stim_rst[t]) != (
                    model.stim_ui[start], model.stim_uio[start], model.stim_rst[start]):
                f.write(f"{t - start} {model.stim_ui[start]:x} {model.stim_uio[start]:x} {model.stim_rst[start]:x}\n")
                start = t
    done = subprocess.run([str(OSS / "bin" / "vvp.exe"), str(image), f"+STIM={stim.as_posix()}",
                           f"+OUT={out.as_posix()}"], env=tool_env(), capture_output=True, text=True, cwd=work)
    (work / f"{model.name}.vvp.log").write_text(done.stdout + done.stderr)
    if done.returncode:
        raise RuntimeError(f"{model.name}: vvp failed:\n{done.stdout[-2000:]}{done.stderr[-2000:]}")
    rows = [line.split() for line in out.read_text().splitlines()]
    if not rows or rows[-1][0] != "END" or int(rows[-1][1]) != n:
        raise AssertionError(f"{model.name}: RTL run did not cover all {n} cycles")
    pins = [bytearray(n), bytearray(n), bytearray(n)]
    changes = rows[:-1]
    for i, row in enumerate(changes):
        first = int(row[0])
        last = int(changes[i + 1][0]) if i + 1 < len(changes) else n
        for k in range(3):
            if set(row[1 + k]) - {"0", "1"}:
                raise AssertionError(f"{model.name}: unresolved RTL output at cycle {first}: {row[1:]}")
            pins[k][first:last] = bytes([int(row[1 + k], 2)]) * (last - first)
    uo, uio, oe = (bytes(p) for p in pins)
    for label, a, b in (("uo_out", uo, model.uo), ("uio_out", uio, model.uio), ("uio_oe", oe, model.oe)):
        if a != b:
            t = next(i for i in range(n) if a[i] != b[i])
            raise AssertionError(f"{model.name}: RTL {label} differs from model at cycle {t}: {a[t]:#x} != {b[t]:#x}")
    stim.unlink()
    out.unlink()
    return Trace(model.name, "rtl", model.stim_ui, model.stim_uio, model.stim_rst, uo, uio, oe,
                 model.capture_start, model.capture_end, model.pullups, model.expected_wave)


# ------------------------------------------------------------------------------------------------ wires and VCD
def resolve_uio(trace: Trace, bias: int = 0) -> bytes:
    pull = trace.pullups | bias
    table = {}
    out = bytearray(len(trace.uio))
    for t, key in enumerate(zip(trace.uio, trace.oe)):
        v = table.get(key)
        if v is None:
            v = table[key] = (key[0] & key[1]) | (pull & ~key[1] & 0xFF)
        out[t] = v
    return bytes(out)


@dataclass
class Window:
    start: int                    # first exported cycle
    end: int
    frame_start: int | None       # cycle where the campaign frame begins (None for the bridge)
    signals: dict                 # name -> bytearray of 0/1, one per exported cycle


def window(trace: Trace) -> Window:
    pm = pinmap(trace.name)
    wire = resolve_uio(trace, pm.bias)
    sources = {"uio": wire, "uo": trace.uo, "uin": trace.stim_uio}
    start, end = trace.capture_start, trace.capture_end
    if pm.lead == "reset":
        start = 0
    elif pm.lead == "idle":
        start = next(t for t in range(start, end)
                     if all((sources[pm.signals[s][0]][t] >> pm.signals[s][1]) & 1 == level
                            for s, level in pm.idle.items()))
    frame = None
    if trace.expected_wave:
        # Same location rule as campaign_tb: the complete expected waveform must be on the resolved wire.
        plain = resolve_uio(trace)[trace.capture_start:trace.capture_end]
        index = bytes(v & 15 for v in plain).find(trace.expected_wave)
        if index < 0:
            raise AssertionError(f"{trace.name} ({trace.source}): campaign waveform absent from the pins")
        frame = trace.capture_start + index
    signals = {}
    for sig, (kind, bit) in pm.signals.items():
        table = bytes((v >> bit) & 1 for v in range(256))
        signals[sig] = bytearray(sources[kind][start:end].translate(table))
    return Window(start, end, frame, signals)


def write_vcd(path: Path, signals: dict, comment: str = "") -> None:
    names = list(signals)
    n = len(signals[names[0]])
    ids = {name: chr(33 + i) for i, name in enumerate(names)}
    lines = ["$date 2026-12-07 $end", "$version metronome vcd_export.py $end", f"$comment {comment} $end",
             "$timescale 1ps $end", "$scope module metronome $end",
             *[f"$var wire 1 {ids[s]} {s} $end" for s in names], "$upscope $end", "$enddefinitions $end",
             "#0", "$dumpvars", *[f"{signals[s][0]}{ids[s]}" for s in names], "$end"]
    changes: dict[int, list[str]] = {}
    for s in names:
        data = signals[s]
        prev = data[0]
        t = data.find(1 - prev, 1)
        while t >= 0:
            prev = data[t]
            changes.setdefault(t, []).append(f"{prev}{ids[s]}")
            t = data.find(1 - prev, t + 1)
    for t in sorted(changes):
        lines.append(f"#{t * CYCLE_PS}")
        lines += changes[t]
    lines.append(f"#{n * CYCLE_PS}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="ascii", newline="\n")


def export(trace: Trace, path: Path) -> Window:
    w = window(trace)
    write_vcd(path, w.signals,
              f"{trace.name} source={trace.source} cycles={w.start}..{w.end} one sample per {CYCLE_PS} ps cycle")
    return w


def save_pins(trace: Trace, path: Path) -> None:
    """Raw evidence, concatenated per-cycle byte streams: uo_out, uio_out, uio_oe, ui_in, uio_in, rst_n."""
    with gzip.GzipFile(path, "wb", mtime=0) as f:
        for block in (trace.uo, trace.uio, trace.oe, trace.stim_ui, trace.stim_uio, trace.stim_rst):
            f.write(block)
