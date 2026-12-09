#!/usr/bin/env python3
"""Rebuild the data block of the offline Metronome v5 Protocol Studio (docs/studio/index.html).

    python code/host2/export_studio_data.py              # same as --write: update the page in place
    python code/host2/export_studio_data.py --check      # exit 1 if the page differs from the repository evidence
    python code/host2/export_studio_data.py --out X.html # write a copy elsewhere

The page's HTML, CSS and JavaScript are hand-maintained in docs/studio/index.html; only the JSON inside
<script type="application/json" id="studio-data"> is generated. Inputs:

* LCT tables and addresses      code/host2/metronome2_tools/v5_tables.py
* scenario bindings/stimulus    code/tests/lockstep_v2/test_v5_features.py (builders only, nothing is simulated)
* golden LCT traces             sim/reference/metronome2/line.py (the cycle model's own Line class)
* RTL waveforms and decodes     data/raw/v5_optb_verify_20261208/v5_demos/rtl/ (VCDs, sigrok-cli logs, summaries)
* campaign and status claims    data/processed/, data/raw/sigrok_*, wiki/ (each quoted claim is re-checked)
* CI and formal claims          data/raw/hardcaml_ci_48085480752/, data/raw/hardcaml_ci_48204384955/,
                                data/raw/tt_gds_v5_ci_48204384969/, data/raw/v5_optb_nec_nominal_20261208/,
                                data/raw/asiclib_v5_optb_20261208/, formal/asiclib_v5/,
                                data/processed/v5_gl_sdf_20261209/, data/processed/v5_rtl_eq_netlist_20261209/

data/ is Git-ignored, so this needs the local evidence folders. Needs Python 3.12+ and pytest (imported by the
scenario module). Output is deterministic: no timestamps, no absolute paths.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import re
import sys
import types
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]
for _p in (ROOT / "code" / "host2", ROOT / "sim" / "reference", ROOT / "code" / "tests" / "lockstep_v2",
           ROOT / "code" / "tests" / "sigrok"):
    sys.path.insert(0, str(_p))

PAGE = ROOT / "docs" / "studio" / "index.html"
OPTION_B = "data/raw/v5_optb_verify_20261208"
OPTION_B_REV = "7784a2f (Option B), 2026-12-08/09"
RTL = f"{OPTION_B}/v5_demos/rtl"
DEMO_REPORT = "data/processed/v5_demos_20261207/report.md"
GDS_REPORT = "data/processed/v5_gds_prep_20261207/report.md"
V4_REGS_REPORT = "data/processed/v5_optb_v4_regs_20261208/report.md"
NEC_REPORT = "data/processed/v5_nec_nominal_20261208/report.md"
NEC_SUMMARY = "data/raw/v5_optb_nec_nominal_20261208/rtl/v5_nec_ir_nominal_summary.json"
LEAN_REPORT = "data/processed/asiclib_v5_20261208/report.md"
LEAN_3B_REPORT = "data/processed/asiclib_v5_phase3b_20261208/report.md"
LEAN_DIR = "formal/asiclib_v5/lean/MetronomeV5"
LEAN_OPTION_B = "data/raw/asiclib_v5_optb_20261208"
HC_CI_LOG = "data/raw/hardcaml_ci_48085480752/gh_run_48085480752.log"
HC_REPORT = "data/processed/hardcaml_20261207/report.md"
HC_GATE_EQUIV = "data/raw/hardcaml_ci_48204384955/hardcaml-equivalence/hardcaml-logs/gate_equiv.log"
HC_GATE_EQY = "data/raw/hardcaml_ci_48204384955/hardcaml-equivalence/hardcaml-logs/gate_eqy.log"
GL_SDF_REPORT = "data/processed/v5_gl_sdf_20261209/report.md"
RTL_EQ_REPORT = "data/processed/v5_rtl_eq_netlist_20261209/report.md"
SIGROK_SUMMARY = "data/processed/sigrok_20261207/summary.json"
SIGROK_RUN1 = "data/raw/sigrok_20261207/run1/manifest.json"
SIGROK_FIX4 = "data/raw/sigrok_20261207_fix4/manifest.json"
V2_CAMPAIGN = "data/processed/v2_protocol_campaign_20261115/report.md"
EVIDENCE_MD = "wiki/EVIDENCE.md"
SPEC = "wiki/SPEC_V2.md"
BLOCK = re.compile(r'(<script type="application/json" id="studio-data">)(.*?)(</script>)', re.S)

_INPUTS: dict[str, str] = {}


def fail(msg: str):
    raise SystemExit(f"export_studio_data: {msg}")


def require(cond, msg: str):
    if not cond:
        fail(msg)


def read(rel: str) -> str:
    """Read a repository text file (newlines normalised) and record its SHA-256 as an input."""
    path = ROOT / rel
    if not path.is_file():
        fail(f"missing input {rel} (data/ is Git-ignored; run this where the evidence folders exist)")
    text = path.read_text(encoding="utf-8-sig")
    _INPUTS[rel] = hashlib.sha256(text.encode("utf-8")).hexdigest()
    return text


def read_json(rel: str):
    return json.loads(read(rel))


def quoted(rel: str, *needles: str) -> str:
    """A claim is only exported while its source file still says it."""
    text = read(rel)
    for n in needles:
        require(n in text, f"{rel} no longer contains {n!r}; update the claim in this exporter")
    return rel


def bitstr(bits) -> str:
    return "".join(str(int(b)) for b in bits)


# =============================================================================== LCT presets and golden traces
# key: (title, scenario in test_v5_features.SCENARIOS, line / LCT index, one-line description)
PRESETS = {
    "usb_tx": ("USB full-speed TX", "usb_fs", 0, "NRZI (0 = transition) plus a stuffed 0 after six 1s, also after a final run."),
    "usb_rx": ("USB full-speed RX", "usb_fs", 1, "NRZI decode and destuffing. A seventh 1 sets LCTERR."),
    "usb_tx_nostuff": ("USB NRZI without stuffing (negative control)", "usb_fs_bad", 0, "Deliberately non-conforming sender; the RX table flags it."),
    "can_tx": ("CAN 2.0 TX", "can", 0, "A complementary stuff bit after five equal bits. Stream bit 1 = drive dominant."),
    "can_rx": ("CAN 2.0 RX", "can", 1, "Destuffing. A sixth equal bit is a stuff error (LCTERR)."),
    "hdlc_tx": ("HDLC TX", "hdlc", 0, "A stuffed 0 after five 1s."),
    "hdlc_rx": ("HDLC RX", "hdlc", 1, "Destuffing. A sixth 1 (flag or abort inside the body) sets LCTERR."),
    "bmc_tx": ("Biphase mark TX", "bmc", 0, "Two beats per bit: toggle at the start, toggle mid-bit for a 1."),
    "nec_tx": ("NEC IR envelope TX", "nec_ir", 0, "Leader, pulse-distance bits and stop mark. out1 selects the MOD2 beat length."),
}


def scenario_bindings():
    """What each verified scenario loads: LCT bytes, LINE fields, stream data and VCD wire names."""
    try:
        import test_v5_features as t
    except ImportError as exc:  # pytest missing
        fail(f"cannot import code/tests/lockstep_v2/test_v5_features.py: {exc}")
    read("code/tests/lockstep_v2/test_v5_features.py")
    record = {}
    orig = (t.Demo.lct, t.Demo.line, t.Demo.stream)

    def lct(self, k, tab):
        record["lct"][k] = bytes(tab)
        orig[0](self, k, tab)

    def line(self, l, **kw):
        record["line"][l] = dict(kw)
        orig[1](self, l, **kw)

    def stream(self, k, rx, start, data=b"", length=None, msb=False):
        record["stream"][k] = {"rx": bool(rx), "data": bytes(data), "msb": bool(msb)}
        orig[2](self, k, rx, start, data, length, msb)

    t.Demo.lct, t.Demo.line, t.Demo.stream = lct, line, stream
    out = {}
    try:
        for name in sorted({p[1] for p in PRESETS.values()}):
            record.update(lct={}, line={}, stream={})
            demo = t.SCENARIOS[name]()
            out[name] = {"lct": dict(record["lct"]), "line": dict(record["line"]), "stream": dict(record["stream"]),
                         "wires": dict(demo.wires)}
    finally:
        t.Demo.lct, t.Demo.line, t.Demo.stream = orig
    return out


def stream_bits(vt, s) -> list:
    return (vt.msb_bits if s["msb"] else vt.lsb_bits)(s["data"])


def reference_wire(vt, key: str, bits: list) -> tuple[str, list]:
    """Independent line coding of `bits` (not derived from the tables)."""
    if key.startswith("usb_tx_nostuff"):
        q, out = 0, []
        for b in bits:
            q ^= 1 - b
            out.append(q)
        return "plain NRZI encoder (exporter)", out
    if key.startswith("usb"):
        return "v5_tables.usb_wire", vt.usb_wire(bits)
    if key.startswith("can"):
        return "v5_tables.stuff_wire(n=5, complement_equal)", vt.stuff_wire(bits, 5, complement_equal=True)
    if key.startswith("hdlc"):
        return "v5_tables.stuff_wire(n=5)", vt.stuff_wire(bits, 5)
    if key.startswith("bmc"):
        return "v5_tables.bmc_wire", vt.bmc_wire(bits)
    fail(f"no reference encoder for {key}")


def _line(vt, tab: bytes, mode: int, q0: int):
    """A cycle-model Line with an LCT loaded and only the fields its direct paths read."""
    from metronome2.line import Line
    ln = Line(0)
    ln.lct = types.SimpleNamespace(TAB=bytearray(tab))
    ln.cfg[0x14:0x18] = vt.lut5(lambda i: i & 1).to_bytes(4, "little")          # IN0 = sampled bit
    ln.cfg[0x1F] = vt.v5_byte(ser=vt.SER_RX if mode & 2 else vt.SER_TX, lct_en=1, lct_mode=mode)
    ln.decode()
    ln.STAGED = q0
    # phase-1 results that Line.comb() would produce; only the beat matters here
    ln.start = ln.accept = ln.hold = ln.adv = ln.tapmiss_ev = False
    ln.wrap, ln.nx, ln.fired_next, ln.w_next, ln.snap = True, 0, 0, 0, 0
    return ln


def model_tx(vt, tab: bytes, mode: int, q0: int, bits: list, cap: int) -> list:
    """Run the model's TX path; one tuple (symbol[1:0], state, q, advanced) per committed beat."""
    ln = _line(vt, tab, mode, q0)
    pos = [0]

    class S:
        MODE, CV, MSB, BIDX = 0, 1, 0, 0

        @property
        def END(self):
            return pos[0] >= len(bits)

        @property
        def CUR(self):
            return 0 if self.END else bits[pos[0]]

    streams = (S(), S())
    out = []

    def done(adv):
        out.append((ln.COMMITTED & 3, ln.lct_st, ln.lct_q, int(adv)))
        pos[0] += int(adv)

    ln.v5_comb(streams, False, False)                       # start cycle (RUN rises)
    ln.RUN = 1
    ln.start_commit()
    if not bits:
        return out
    done(ln.auto_adv)
    while len(out) < cap:
        ln.beat = 1
        ln.v5_comb(streams, False, False)
        if ln.tx_beat is None:
            break
        adv = ln.auto_adv
        ln.commit(None, None)
        done(adv)
    return out


def model_rx(vt, tab: bytes, mode: int, q0: int, bits: list) -> list:
    """Run the model's RX path; one tuple (state, q, pushed, bit, lcterr_event) per sample."""
    ln = _line(vt, tab, mode, q0)

    class S:
        MODE, END, CV, MSB, BIDX, CUR = 1, False, 1, 0, 0, 0

    streams = (S(), S())
    ln.RUN = 1
    ln.start_commit()
    out = []
    for r in bits:
        ln.beat, ln.SNAP_D, ln.SN, ln.REM = 0, 1, r, 0
        ln.v5_comb(streams, False, False)
        we, bit, err = ln.rx_we, ln.rx_bit, ln.lcterr_ev
        ln.commit(None, None)
        out.append((ln.lct_st, ln.lct_q, int(we), int(bit) if we else 0, int(err)))
    return out


def pack_tx(trace) -> str:
    return "".join(f"{sym | st << 2 | q << 5 | adv << 6:02x}" for sym, st, q, adv in trace)


def pack_rx(trace) -> str:
    return "".join(f"{st | q << 3 | we << 4 | bit << 5 | err << 6:02x}" for st, q, we, bit, err in trace)


def nec_runs(trace, mod: int, mod2: int) -> list:
    """(level, duration in MOD units) runs of the NEC envelope; out1 selects MOD2 (MOD2_SEL = 2)."""
    runs = []
    for sym, *_ in trace:
        level, dur = sym & 1, (mod2 if sym >> 1 & 1 else mod) / mod
        if runs and runs[-1][0] == level:
            runs[-1][1] += dur
        else:
            runs.append([level, dur])
    return runs


def nec_reference_runs(vt, data: bytes) -> list:
    """NEC frame in 562.5 us units, from the protocol rules and the four payload bytes of the stream."""
    runs = [[0, 7], [1, 16], [0, 8]]
    for b in vt.lsb_bits(data[4:]):
        runs += [[1, 1], [0, 3 if b else 1]]
    runs.append([1, 1])
    return [[lv, float(n)] for lv, n in runs]


def build_lct():
    from metronome2_tools import v5_tables as vt
    for rel in ("code/host2/metronome2_tools/v5_tables.py", "sim/reference/metronome2/line.py"):
        read(rel)
    require(set(PRESETS) == set(vt.TABLES), f"preset list {sorted(PRESETS)} != v5_tables.TABLES {sorted(vt.TABLES)}")
    binds = scenario_bindings()
    presets, golden = [], []
    for key in vt.TABLES:
        title, scn, line, desc = PRESETS[key]
        b = binds[scn]
        tab = vt.TABLES[key]()
        vt.check_table(tab)
        require(b["lct"].get(line) == tab, f"scenario {scn} does not load {key} into LCT{line}")
        cfg = b["line"][line]
        v5 = cfg["v5"]
        mode = v5 >> 6 & 3
        rx = bool(mode & 2)
        require(bool(v5 >> 5 & 1) and rx == key.endswith("_rx"), f"{key}: unexpected LINE.V5 {v5:#x}")
        tx_stream = b["stream"][b["line"][0]["v5"] >> 4 & 1]
        bits = stream_bits(vt, tx_stream)
        p = {"key": key, "title": title, "desc": desc, "lct": line, "dir": "rx" if rx else "tx", "mode": mode,
             "v5": v5, "mod": cfg["mod"], "mod2": cfg.get("mod2", 0), "mod2_sel": v5 & 3, "q0": 0,
             "table": tab.hex(), "scenario": "v5_" + scn, "bytes": tx_stream["data"].hex(),
             "msb": tx_stream["msb"]}
        if key == "nec_tx":
            trace = model_tx(vt, tab, mode, 0, bits, 4 * len(bits))
            got = nec_runs(trace, p["mod"], p["mod2"])
            want = nec_reference_runs(vt, tx_stream["data"])
            require(got == want, f"nec_tx: model envelope differs from the NEC rules: {got[:6]} vs {want[:6]}")
            p.update(stim=bitstr(bits), ref_name="NEC envelope from the protocol rules", ref="", ref_runs=want)
        elif not rx:
            ref_name, wire = reference_wire(vt, key, bits)
            trace = model_tx(vt, tab, mode, 0, bits, 4 * len(bits))
            got = [t[0] & 1 for t in trace]
            require(got == wire, f"{key}: model wire differs from {ref_name}")
            p.update(stim=bitstr(bits), ref_name=ref_name, ref=bitstr(wire))
        else:
            ref_name, wire = reference_wire(vt, key.replace("_rx", "_tx"), bits)
            trace = model_rx(vt, tab, mode, 0, wire)
            got = [t[3] for t in trace if t[2]]
            require(got == bits and not any(t[4] for t in trace), f"{key}: model RX does not recover the stream")
            p.update(stim=bitstr(wire), ref_name="the transmitted stream bits", ref=bitstr(bits))
        presets.append(p)
        golden.append({"id": key, "table": tab.hex(), "mode": mode, "q0": 0, "stim": p["stim"],
                       "trace": pack_rx(trace) if rx else pack_tx(trace)})
    rng = random.Random(20261208)
    for i in range(32):                                     # random tables: every q_op, hold and err combination
        mode = i % 4
        tab = bytes(rng.randrange(256) for _ in range(16))
        q0 = rng.randrange(2)
        bits = [rng.randrange(2) for _ in range(48)]
        trace = pack_rx(model_rx(vt, tab, mode, q0, bits)) if mode & 2 else pack_tx(model_tx(vt, tab, mode, q0, bits, 96))
        golden.append({"id": f"random{i}", "table": tab.hex(), "mode": mode, "q0": q0, "stim": bitstr(bits),
                       "trace": trace})
    lct = {"addr": [vt.lct_addr(0), vt.lct_addr(1)], "v5_addr": [vt.line_addr(0, 0x1F), vt.line_addr(1, 0x1F)],
           "stat_addr": [vt.lrt_addr(0, vt.LRT_STAT), vt.lrt_addr(1, vt.LRT_STAT)],
           "stat_lcterr": vt.STAT_LCTERR, "presets": presets, "golden": golden}
    return lct, binds


# =============================================================================== captured waveforms
WAVES = {
    "usb_fs": {"title": "USB full speed, 12 Mbit/s DATA0", "log": "v5_usb_fs.usb_fs.log"},
    "can": {"title": "CAN 2.0A, 1 Mbit/s", "log": "v5_can.can.log"},
    "nec_ir": {"title": "NEC infrared (pulse distance)", "log": "v5_nec_ir.ir_nec.log"},
}
# lane -> annotation classes, per decoder
LANES = {
    "usb_fs": [("packet", "Packet", {"packet-data0"}),
               ("fields", "Fields", {"sync-ok", "pid", "data", "crc16-ok"}),
               ("bits", "Bits / stuff", {"bit", "stuffbit"}),
               ("symbols", "Symbols", {"sym-k", "sym-j", "sym-se0"}),
               ("markers", "SOP / EOP", {"sop", "eop"})],
    "can": [("fields", "Fields", {"sof", "id", "rtr", "ide", "reserved-bit", "dlc", "data", "crc-sequence",
                                  "crc-delimiter", "ack-slot", "ack-delimiter", "eof"}),
            ("bits", "Bits / stuff", {"bit", "stuff-bit"})],
    "nec_ir": [("device", "Remote", {"remote"}),
               ("fields", "Frame", {"leader-code", "addr", "addr-inv", "cmd", "cmd-inv", "stop-bit"}),
               ("timing", "Leader", {"agc-pulse", "longpause"}),
               ("bits", "Bits", {"bit"})],
}
ROW = re.compile(r"^(\d+)-(\d+) ([a-z0-9_\-]+)-\d+: ([^:]+): (.*)$")


def parse_vcd(text: str, name: str) -> dict:
    m = re.search(r"\$comment (\S+) cycles (\d+)\.\.(\d+), one sample per cycle, (\d+) ps per cycle "
                  r"\(time scale x(\d+)\) \$end", text)
    require(m, f"{name}: unrecognised VCD comment")
    lo, hi, step, scale = (int(m[i]) for i in (2, 3, 4, 5))
    require("$timescale 1ps $end" in text and step == 16667 * scale, f"{name}: unexpected timescale")
    ids = {i: n for i, n in re.findall(r"\$var wire 1 (\S+) (\S+) \$end", text)}
    require(ids, f"{name}: no wires")
    sig = {n: {"name": n, "init": None, "edges": []} for n in ids.values()}
    t, dumping, end = 0, False, 0
    for raw in text.split("$enddefinitions $end", 1)[1].split():
        if raw == "$dumpvars":
            dumping = True
        elif raw == "$end":
            dumping = False
        elif raw.startswith("#"):
            ps = int(raw[1:])
            require(ps % step == 0, f"{name}: time {ps} is off the sample grid")
            t = ps // step
            end = max(end, t)
        else:
            require(raw[0] in "01" and raw[1:] in ids, f"{name}: unexpected token {raw!r}")
            s = sig[ids[raw[1:]]]
            if dumping:
                s["init"] = int(raw[0])
            else:
                level = s["init"] ^ (len(s["edges"]) & 1)
                require(int(raw[0]) != level, f"{name}: repeated value on {s['name']}")
                s["edges"].append(t)
    require(end == hi - lo, f"{name}: VCD ends at {end}, comment says {hi - lo}")
    return {"lo": lo, "hi": hi, "samples": end, "step_ps": step, "scale": scale, "signals": list(sig.values())}


def portable(arg: str) -> str:
    """Repository-relative form of a logged argument (no user directories in the page)."""
    a = arg.replace("\\", "/")
    if a.lower().endswith("/sigrok-cli.exe"):
        return "sigrok-cli"
    i = a.find("data/raw/")
    return a[i:] if i >= 0 else a


def parse_log(text: str, name: str):
    head, rest = text.split("\n--- stderr\n", 1)
    stderr, stdout = rest.split("--- stdout\n", 1)
    argv = json.loads(re.search(r"^argv: (.*)$", head, re.M)[1])
    code = int(re.search(r"^exit: (-?\d+)$", head, re.M)[1])
    require(code == 0, f"{name}: sigrok-cli exit {code}")
    rows = []
    for ln in stdout.splitlines():
        m = ROW.match(ln)
        require(m or not ln.strip(), f"{name}: unparsed sigrok line {ln!r}")
        if m:
            rows.append((int(m[1]), int(m[2]), m[3], m[4], m[5].rstrip()))
    return [portable(a) for a in argv], code, stderr.strip(), stdout.rstrip("\n"), rows


def build_waves(binds):
    quoted(DEMO_REPORT, "pad-level VCDs produced by `write_vcd` from the Icarus outputs, not Icarus `$dumpvars`")
    waves = []
    for key, spec in WAVES.items():
        name = "v5_" + key
        vcd_rel = f"{RTL}/{name}.vcd"
        w = parse_vcd(read(vcd_rel), vcd_rel)
        log_rel = f"{RTL}/logs/{spec['log']}"
        argv, code, stderr, stdout, rows = parse_log(read(log_rel), log_rel)
        summary_rel = f"{RTL}/{name}_summary.json"
        summary = read_json(summary_rel)
        require(summary["source"] == "rtl" and summary["mismatches"] == 0, f"{summary_rel}: not a clean RTL run")
        texts = {(r[3], r[4]) for r in rows}
        facts = summary["facts"]
        decoded = next(v for k, v in facts.items() if k.startswith("sigrok_"))
        for v in decoded.values():
            for item in v if isinstance(v, list) else [v]:
                if isinstance(item, str):
                    require(any(item == t for _, t in texts), f"{log_rel}: summary decode {item!r} not in the log")
        if key == "usb_fs":
            sop = min(r[0] for r in rows if r[3] == "sop")
            require(w["lo"] + sop == facts["sync_cycle"], "usb_fs: sigrok SOP does not align with the summary sync cycle")
        lanes, used = [], set()
        for lane, label, classes in LANES[key]:
            items = [[a, b, cls, txt] for a, b, _, cls, txt in rows if cls in classes]
            require(items, f"{log_rel}: no annotations for lane {lane}")
            used |= classes
            lanes.append({"key": lane, "label": label, "items": sorted(items)})
        extra = {r[3] for r in rows} - used
        require(not extra, f"{log_rel}: annotation classes not shown: {extra}")
        for s in w["signals"]:
            s["pin"] = f"uio[{binds[key]['wires'][s['name']]}]"
        waves.append({"key": key, "title": spec["title"], "scenario": name, "vcd": vcd_rel,
                      "vcd_sha256": _INPUTS[vcd_rel], "log": log_rel, "summary_path": summary_rel, **w,
                      "lanes": lanes, "argv": argv, "exit": code, "stderr": stderr, "stdout": stdout,
                      "rtl_cycles": summary["cycles"], "mismatches": summary["mismatches"],
                      "spi_sck": summary["spi_sck"], "sram": summary["sram"]})
    return waves


# =============================================================================== evidence table
TIERS = [
    ["v5-sigrok", "v5 RTL + sigrok-cli", "Full-chip Icarus RTL in lockstep with the cycle model; the RTL pin VCD decoded by stock sigrok-cli."],
    ["v5-rtl", "v5 RTL lockstep", "Full-chip Icarus RTL in lockstep with the cycle model; checked by in-repository decoders or SPI read-back."],
    ["v4-on-v5", "v4 regression on Option B (7784a2f)", "v4 behaviour verified on Option B RTL (7784a2f)."],
    ["v5-formal", "v5 formal (Lean / Yosys / EQY)", "Bounded Lean theorems over the generated Option B model, line-unit Hardcaml equivalence, and post-route formal checks with the revisions shown."],
    ["v5-phys", "v5 synthesis, place & route, GL/SDF & post-route CDC", "Local synthesis, CI GDS runs (including passing 48204384969 on 7784a2f), routed GL/3-corner SDF (A4 limits) and post-route CDC."],
    ["campaign", "50-family campaign (v4 RTL)", "Transmit-waveform campaign decoded by sigrok-cli on RTL baseline 1b9257d. Not re-run on v5."],
    ["v4-qual", "v4 physical / formal", "Earlier qualification of v4 netlists and RTL. It does not carry over to v5."],
    ["pending", "Open and pending items", "Inconclusive whole-chip RTL-to-routed equivalence and pending silicon/RP2350 hardware checks."],
]


def row(tier, name, status, result, source, rev, kind=""):
    return {"tier": tier, "name": name, "status": status, "result": result, "source": source, "rev": rev,
            "kind": kind}


def build_v4_regressions(out: list):
    quoted(V4_REGS_REPORT, "bac2b9e17706d1153aee2a171466fcb20fce2939316b933a718fc8d19bdcb243",
           "7784a2f1d828ac9f0e740e230b5fe8f9f139b10d", "| **Total** | 421 | 0 | 0 | 1 | 1 |",
           "| **Total across 11 recorded simulations** | **2,106,867** | **2,106,803** | **0** |", "0x4d455401")
    quoted(EVIDENCE_MD, "v4 regressions on Option B", "**421 passed, 0 failed, 1 skipped, 1 xfailed**",
           "**2,106,803**")
    for name, result, kind in (
            ("v4 regression totals", "421 passed, 0 failed, 1 skipped and 1 xfailed. 2,106,803 full-chip RTL cycles across 11 simulations, 0 mismatches.", "suite"),
            ("JTAG TAP driven by unmodified OpenOCD", "3/3 passed; IDCODE 0x4D455401; 235,260 full-chip RTL cycles, 0 pin mismatches.", "protocol"),
            ("Score compiler and protocol library suites", "365 passed, 1 skipped (slow Wiegand, passes when run separately), 1 xfailed (HDLC stuffing gap G6); 960,820 RTL cycles in 6 compiled cases, 0 mismatches.", "suite"),
            ("Auto-learning firmware (UART / Manchester)", "45/45 passed. This suite is cycle model only; its RTL runs are in the flagship row.", "protocol"),
            ("Flagship demos: learner and tri-protocol hub", "8/8 passed: 4 model and 4 RTL runs (910,723 cycles, 0 mismatches), including UART + SPI + Manchester at once.", "protocol")):
        out.append(row("v4-on-v5", name, "PASS", result, V4_REGS_REPORT, "7784a2f (Option B), 2026-12-09", kind))


def build_nec_nominal(out: list):
    quoted(NEC_REPORT, "## Option B confirmation (`7784a2f`)", "| Cycles, model / full-chip Icarus RTL | 4,470,353 / 4,470,353 |",
           "`0x59` / `0x16` (inverses `0xA6` / `0xE9`)", "no 38 kHz carrier",
           "7784a2f1d828ac9f0e740e230b5fe8f9f139b10d")
    s = read_json(NEC_SUMMARY)
    require(s["source"] == "rtl" and s["cycles"] == 4470353 and s["mismatches"] == 0, f"{NEC_SUMMARY}: unexpected run")
    out.append(row("v5-sigrok", "NEC infrared TX at nominal 562.5 us timing", "PASS",
                   "sigrok ir_nec: address 0x59/0xA6, command 0x16/0xE9. Unit 33,750 cycles. 4,470,353 cycles on model "
                   "and full-chip RTL, 0 pin mismatches, 0 core instructions. Shortened-space negative controls rejected. "
                   "Baseband active-high envelope, no 38 kHz carrier.", NEC_REPORT, "7784a2f (Option B), 2026-12-09",
                   "protocol"))


def build_formal(out: list):
    quoted(LEAN_REPORT, "All 8,267 cycles", "theorem tmmask_end_to_end", "There is no `sorryAx` or `Classical.choice`")
    quoted(LEAN_3B_REPORT, "`MetronomeV5.Mod2.mod2_end_to_end`", "`MetronomeV5.Lct.lct_end_to_end`",
           "## Option B regeneration", "14,335 / 412 / 330", "All 36,100 pin rows matched across the 7 pins")
    manifest_rel = f"{LEAN_DIR}/Model.manifest.json"
    model_sha = read_json(manifest_rel)["source_sha256"]
    quoted(LEAN_3B_REPORT, f"`{model_sha}`")
    quoted(f"{LEAN_OPTION_B}/model_stats.txt", f"new {model_sha}", "nodes 14331 -> 14335",
           "state names 2733; memories 3", "register_bits 3887")
    quoted(f"{LEAN_OPTION_B}/lake_build.log.out", "Build completed successfully (67 jobs).")
    quoted(f"{LEAN_OPTION_B}/lake_build.log", "exit=0")
    quoted(f"{LEAN_OPTION_B}/crosscheck_stimulus.log", "MATCH")
    quoted(f"{LEAN_OPTION_B}/crosscheck_phase3b.log", "MATCH")
    quoted(f"{LEAN_OPTION_B}/rtl_equiv.time.log", "exit=0")
    skip_log = quoted(f"{LEAN_OPTION_B}/rtl_equiv.stdout.log", "SKIPPED (memories, 0.0 s)")
    for name in ("Tmmask", "TmmaskProof", "Mod2", "Mod2Proof", "Lct", "LctProof"):
        require(not re.search(r"\b(sorry|admit)\b", read(f"{LEAN_DIR}/{name}.lean")), f"{name}.lean has a proof hole")
    quoted(EVIDENCE_MD, "`asiclib rtl-equiv` ran and exited 0 with `SKIPPED (memories, 0.0 s)`", "**36,100** cycles")
    rev = "Option B model, ASIClib 2cc9169, 2026-12-08"
    for name, result, src in (
            ("Lean: TMMASK at the chip pins", "An early follower edge flags TAPMISS exactly when TMMASK = 0; 8,267 cycles; a model of RTL with TMMASK deleted fails the check.", f"{LEAN_DIR}/TmmaskProof.lean"),
            ("Lean: MOD2 pulse lengths at the chip pins", "Four 8-cycle pulses with MOD2 off, four 13-cycle pulses with it on; no core program.", f"{LEAN_DIR}/Mod2Proof.lean"),
            ("Lean: line-coding loopback and LCTERR", "Stuffed NRZI receives 0xFE; the illegal stream receives 0x7E and LCTERR reads 0x02, 0x02, then 0x00 after clearing it; no core program.", f"{LEAN_DIR}/LctProof.lean")):
        out.append(row("v5-formal", name, "PASS", result + " Bounded proof on the generated model, 0 sorry/admit.",
                       src, rev, "theorem"))
    out.append(row("v5-formal", "Option B Lean build and Python cross-checks", "PASS",
                   "67 Lean jobs, exit 0, clean axiom audit. 14,335 IR nodes, 2,733 register fields, 3 memories, 3,887 "
                   "register bits. Phase 3A (8,267 cycles) and Phase 3B (36,100 cycles across 7 pins, 0 core instructions) "
                   f"matched byte for byte. Model source SHA-256 {model_sha}.", LEAN_3B_REPORT, rev, "model"))
    out.append(row("v5-formal", "ASIClib rtl-equiv", "SKIPPED",
                   "Ran and exited 0 with SKIPPED (memories, 0.0 s). ASIClib 2cc9169 skips designs with SRAM memories "
                   "or clock gates. RTL-to-model fidelity rests on the generator and Python cross-checks.",
                   skip_log, rev, "equivalence"))

    log = read(HC_CI_LOG)
    emitted = [ln for ln in log.splitlines() if ln.startswith("hardcaml\t") and "[PASS] mutant " in ln]
    require(len(emitted) == 8, f"{HC_CI_LOG}: expected 8 rejected mutants in the hardcaml job, got {len(emitted)}")
    quoted(HC_CI_LOG, "[PASS] gold == gate (emitted/md2_line_hc.v)", "Found 278 $equiv cells",
           "99/99 partitions proved")
    quoted(EVIDENCE_MD, "Hardcaml Linux CI, run `48085480752`", "**278/278** `$equiv` cells", "**99/99** partitions")
    out.append(row("v5-formal", "Hardcaml twin of md2_line equals b48b735 RTL (CI 48085480752)", "PASS",
                   "Linux CI run 48085480752: OCaml 5.2 build, Cyclesim and Score tests, golden diff; src/md2_line.v == "
                   "emitted Verilog, Yosys 278/278 equiv cells, 8/8 mutants rejected, EQY 99/99 partitions, 0 warnings. "
                   "Line unit only.", HC_CI_LOG, "b48b735, 2026-12-08", "equivalence"))
    quoted(HC_REPORT, "## Option B Linux CI (`48204384955`), 2026-12-09",
           "| Gate (newly emitted Hardcaml Verilog) | 272/272 | 104/104 | 0 | 8/8 |",
           "6b2ea747f08a8e39acb8b9029177b8c46ae8c5471e5c4d572f9cc54bada2e79f",
           "**25 Cyclesim tests**", "**4 Score DSL tests**", "**438 checks, 0 errors**")
    quoted(HC_GATE_EQUIV, "Found 272 $equiv cells in equiv:", "Equivalence successfully proven!")
    quoted(HC_GATE_EQY, "Successfully proved equivalence of partition md2_line.accept", "DONE (PASS, rc=0)")
    quoted(EVIDENCE_MD, "### Option B Hardcaml Linux CI", "**272/272**", "**104/104**")
    out.append(row("v5-formal", "Option B Hardcaml Linux CI (48204384955)", "PASS",
                   "Passed in 4m53s (OCaml 5.2.1, Hardcaml v0.17.0, Dune 3.25.0): 25 Cyclesim + 4 Score DSL tests, "
                   "438 directed checks, Score checks, and newly emitted md2_line_hc.v proved 272/272 equiv cells, "
                   "104/104 native EQY partitions (0 warnings), 8/8 mutants rejected (self 610/610 & 112/112 EQY, "
                   "proxy 536/536 & 105/105 EQY, ignore_tmmask neg control caught). Line unit only.",
                   HC_REPORT, OPTION_B_REV, "equivalence"))
    quoted(GDS_REPORT, "578/578 `$equiv` cells proven", "603/603 proven", "rejected: 11 unproven",
           "**2-state equivalence scope:**", "EQY 112/112", "EQY 105/105", "EQY warnings: 0 in the positive runs")
    out.append(row("v5-formal", "Option B md2_line equals b48b735 on defined 2-state inputs", "PASS",
                   "Yosys proved 578/578 cells with HAS_LCT=0 and 603/603 with HAS_LCT=1. The negative control left "
                   "11 unproven. In 4-state evaluation with unknown MOD2_SEL and both moduli above the taps, baseline "
                   "tlt can be 3'bxxx and Option B gives 3'b111. xinit passed 25/25.",
                   GDS_REPORT, OPTION_B_REV, "equivalence"))
    out.append(row("v5-formal", "Option B Hardcaml local self and proxy checks", "PASS",
                   "438 directed checks. Self: Yosys 610/610, EQY 112/112 and negative control rejected. Proxy: "
                   "Yosys 536/536, EQY 105/105. Both killed 8/8 mutants with 0 positive EQY warnings. Score check passed.",
                   GDS_REPORT, OPTION_B_REV, "equivalence"))
    quoted(RTL_EQ_REPORT, "**34/34 bits proved together**", "**4 passed, 0 failed, 0 unknown**",
           "**Whole-chip RTL-to-routed equivalence is inconclusive.**")
    out.append(row("v5-formal", "Post-route reset & synchronizer formal equivalence", "PASS",
                   "Temporal induction proved 34/34 reset and input-synchronizer bits and 4/4 EQY partitions passed "
                   "(swapped-bit mutant caught). Scoped to extracted reset/synchronizer cones under delay-free "
                   "2-state cell models and SRAM cuts; whole-chip equivalence remains inconclusive.",
                   RTL_EQ_REPORT, "7784a2f, CI 48204384969, 2026-12-09", "equivalence"))


def build_physical(out: list):
    quoted(GDS_REPORT, "`47983099250`", "**0.219 mV**", "**0.188 mV**", "**−1.2356**", "+4.2210", "+5.6373",
           "**No violator launches from any `frz` copy or from `frzd`.**", "**All 226 are")
    quoted(EVIDENCE_MD, "Interim physical results, `gds` CI run `47983099250`")
    rev = "8b6f491, CI run 47983099250, 2026-12-08"
    for name, result in (
            ("v5 IR drop with the SRAM power-grid view", "Both nets fully connected; worst 0.219 mV VPWR, 0.188 mV VGND (default sources and activity)."),
            ("v5 routed layout checks", "Netgen LVS clean, routing DRC 0, antenna 0, max slew and capacitance 0, hold met. 226 Magic overlap warnings inside SRAM obstructions. One clock-leaf fanout violation. Precheck not run."),
            ("v5 setup at 16.667 ns, typical and fast corners", "nom_typ +4.221 ns, nom_fast +5.637 ns. No violation on the replicated freeze flops. nom_slow failed with 12 violations and worst slack -1.236 ns.")):
        out.append(row("v5-phys", name, "PASS", result, GDS_REPORT, rev, "physical"))
    out.append(row("v5-phys", "v5 local synthesis replica", "PASS",
                   "Yosys 0.70+190 replica: check reports 0 problems, 2,462 latch cells, 11 replicated "
                   "freeze flops, 359,574 µm² before placement.", GDS_REPORT, "8b6f491 RTL, 2026-12-08", "synthesis"))
    quoted(GDS_REPORT, "**−1.2288 / −11.930 / 30 (30)**", "**69 / 2221 / 247**", "**15 / 15 / 15**",
           "**488,395 µm² / 51.84 %**", "0.480 / 0.192 mV", "0 DRC after 10 iterations",
           "40 of 64 fF", "0.76 of 1.0 ns")
    out.append(row("v5-phys", "GDS CI 48085480881 at 60 MHz", "FAILED",
                   "Wire limit 0. Slow setup worst slack −1.229 ns, TNS −11.930 ns, 30 violations (12 MOD2 fired and "
                   "18 g_s[0].u.pos[7]). Max-slew violations 2,221 / 247 / 69 (slow/typ/fast) and 15 SRAM A_DOUT max-cap "
                   "violations (0.074–0.112 pF, limit 0.064 pF). Netgen LVS clean, detailed routing 0 DRC in 10 iterations, "
                   "IR drop 0.480 mV VPWR / 0.192 mV VGND and standard-cell area 488,395 µm² (51.84%).",
                   GDS_REPORT, "b48b735, LibreLane 3.1.0rc1, 2026-12-08", "physical"))
    out.append(row("v5-phys", "Option B global-routing wire limit pre-route estimate", "ESTIMATED",
                   "GRT_DESIGN_REPAIR_MAX_WIRE_LENGTH set to 150 µm. Pre-route first-order estimates (~40/64 fF SRAM "
                   "A_DOUT cap, ~0.76/1.0 ns slew); routed sign-off is below under CI 48204384969.",
                   GDS_REPORT, OPTION_B_REV, "calculated"))
    quoted(GDS_REPORT, "## 8. Option B Passing CI GDS Run (`48204384969`) Sign-off Metrics (2026-12-09)",
           "**+0.428118 ns**", "**+0.051899 ns**", "**14 / 8 / 8 max-slew violations**",
           "| `nom_slow_1p08V_125C` | +0.428118 | 0.000000 | 0.000000 | 0 | +0.518833 | 0.000000 | 0.000000 | 0 | 14 | 0 | 0 |",
           "**2,462**", "standard cells `528,743 µm²`", "0.561244", "`Final result: Circuits match uniquely.`",
           "0.41123 mV", "0.168218 mV", "9.794834", "PASS, 10/10 checks.", "PASS, `TESTS=1 PASS=1 FAIL=0 SKIP=0`",
           "159376.958 ns", "received HTTP `404 Not Found`")
    out.append(row("v5-phys", "GDS CI 48204384969: 60 MHz STA, precheck & gate smoke", "PASS",
                   "gds, precheck (10/10 checks, 0 SG13CMOS5L DRC items) and gl_test (PASS=1, 159,376.958 ns) passed; "
                   "viewer job failed HTTP 404 (GitHub Pages disabled). At 16.667 ns: setup WS +0.428118 / +4.698766 / "
                   "+5.926480 ns (slow/typ/fast), hold WS +0.518833 / +0.225774 / +0.051899 ns, 0 setup/hold/cap/fanout "
                   "violations, {*u_l/D} 2,462 latches, 528,743 µm² (56.1244% stdcell / 65.7873% total util), 90,409 "
                   "instances, DRT 0 DRC, 0 antenna, Netgen LVS clean, IR drop 0.41123 mV VPWR / 0.168218 mV VGND, typ "
                   "power 9.795 mW. Caveats: 14 / 8 / 8 STA max-slew violations (MAX_SLEW_VIOLATION_CORNERS=[\"\"]), "
                   "226 Magic illegal overlaps (ERROR_ON_ILLEGAL_OVERLAPS=false).",
                   GDS_REPORT, "7784a2f, CI 48204384969, LibreLane 3.1.0rc1, 2026-12-09", "physical"))
    quoted(GL_SDF_REPORT, "| zero | 11/11 | 312,321 | 0 |", "| typ | 9/9 | 248,702 | 0 |",
           "| slow | 9/9 | 248,702 | 0 |", "| fast | 9/9 | 248,702 | 0 |",
           "4,076", "84,015", "FF FF 00 05", "0x2A3", "0x59")
    out.append(row("v5-phys", "Option B routed gate-level and 3-corner SDF simulation", "PASS",
                   "38/38 primary runs passed against metronome2 (1,058,427 compared cycles, 0 mismatches: 11/11 zero-delay "
                   "= 312,321 cyc, 9/9 each typ/slow/fast = 248,702 cyc each; plus 3 byte-identical fresh-process USB-FS "
                   "cross-checks). sigrok decoded USB DATA0 FF FF 00 05, CAN 0x2A3 00 78, NEC 0x59/0xA6 0x16/0xE9 (75x "
                   "stretch). A4/A5 limits: omits SRAM timing (~6.5 ns slow) and cell-to-cell INTERCONNECT (84,015 arcs, "
                   "max 0.098-0.104 ns), 4,076 unsupported TIMINGCHECK warnings/corner (0 other warnings/errors), zero-init SRAM.",
                   GL_SDF_REPORT, "7784a2f netlist, Icarus 14.0 devel, 2026-12-09", "gate-level"))
    quoted(RTL_EQ_REPORT, "asynchronous inputs checked: 16; with a clean 2-flop synchroniser: 16",
           "waivers (reported): 32", "exceptions: 0")
    out.append(row("v5-phys", "Option B post-route structural CDC", "PASS",
                   "cdc_check.py verified 16/16 two-stage input synchronizers, 2 raw-reset sinks, 32 waivers traced to "
                   "synchronized-reset AND gates, and 0 exceptions on the flat routed netlist.",
                   RTL_EQ_REPORT, "7784a2f netlist, CI 48204384969, 2026-12-09", "structural"))


def build_evidence():
    out = []
    v5rev = OPTION_B_REV
    option_b_v5_log = quoted(f"{OPTION_B}/lockstep_v5.log", "32 passed, 2 deselected")
    # The Option B results are tied to the working-tree sources named in section 7.7.
    for rel in ("src/md2_line.v", "src/project.v", "src/md2_core.v", "src/config.json"):
        source = read(rel)
        # Section 7.7 recorded config.json with CRLF and the three Verilog files with LF.
        evidence_text = source.replace("\n", "\r\n") if rel == "src/config.json" else source
        evidence_sha = hashlib.sha256(evidence_text.encode("utf-8")).hexdigest()
        quoted(GDS_REPORT, f"| `{rel}` | `{evidence_sha}`")
        quoted(EVIDENCE_MD, f"`{rel}` `{evidence_sha}`")
    quoted(SPEC, "four audit counterexamples (14.7) pass Icarus RTL lockstep")
    summaries = {p.name[:-len("_summary.json")]: read_json(f"{RTL}/{p.name}")
                 for p in sorted((ROOT / RTL).glob("v5_*_summary.json"))}
    for n, s in summaries.items():
        require(s["mismatches"] == 0, f"{n}: {s['mismatches']} mismatches")
    demos = {n: s for n, s in summaries.items() if not n.startswith("v5_audit_")}
    total = sum(s["cycles"] for s in demos.values())
    require(len(demos) == 12 and total == 340882, f"expected 12 scenarios / 340,882 cycles, got {len(demos)} / {total}")

    def f(n):
        return summaries[n]["facts"]

    def demo(tier, n, name, result, kind):
        out.append(row(tier, name, "PASS", f"{result} {summaries[n]['cycles']:,} RTL cycles, 0 pin mismatches.",
                       f"{RTL}/{n}_summary.json", v5rev, kind))

    u, c, i = f("v5_usb_fs"), f("v5_can"), f("v5_nec_ir")
    demo("v5-sigrok", "v5_usb_fs", "USB full speed TX/RX, 12 Mbit/s",
         f"sigrok usb_packet: {u['sigrok_usb_fs']['packet']}, {u['sigrok_usb_fs']['crc']}, {u['stuff_bits']} stuff bits. "
         "One loopback DATA0 packet: no enumeration or handshake.", "protocol")
    demo("v5-sigrok", "v5_can", "CAN 2.0A TX/RX, 1 Mbit/s",
         f"sigrok can: ID {c['id']}, data {c['data']}, CRC-15 {c['crc15']}, ACK slot NACK (no second node). "
         "sigrok does not verify CRC-15; the in-repo decoder does.", "protocol")
    demo("v5-sigrok", "v5_nec_ir", "NEC infrared TX (MOD2 + LCT)",
         f"sigrok ir_nec: address {i['address']}, command {i['command']}. Unit shortened to {i['unit_cycles']} cycles "
         f"(VCD time stretched x{i['scale']}).", "protocol")
    h = f("v5_hdlc")
    demo("v5-rtl", "v5_hdlc", "HDLC TX/RX stuffing",
         f"Frame {h['frame']}, FCS {h['fcs']}, {h['stuff_bits']} stuff bits.", "protocol")
    demo("v5-rtl", "v5_bmc", "Biphase mark TX", f"Data {f('v5_bmc')['data']}, half bit {f('v5_bmc')['half_bit_cycles']} cycles.",
         "protocol")
    for n, label in (("v5_direct_mod4", "Direct stream TX to pad to RX, 15 Mbit/s"),
                     ("v5_direct_mod2", "Direct stream TX to pad to RX, 30 Mbit/s")):
        demo("v5-rtl", n, label, f"{f(n)['bytes']} bytes, no core moves (model instruction trace).", "capability")
    demo("v5-rtl", "v5_duplex", "Duplex TX + RX on one pin, 15 Mbit/s", f"{f('v5_duplex')['bytes']} bytes.", "capability")
    demo("v5-rtl", "v5_tmmask_0", "TMMASK = 0: early follower edge flags TAPMISS",
         f"LRT.STAT {f('v5_tmmask_0')['lrt_stat']}, ERRSUM {f('v5_tmmask_0')['errsum']} as expected.", "capability")
    demo("v5-rtl", "v5_tmmask_1", "TMMASK = 1 suppresses TAPMISS", "ERRSUM 0.", "capability")
    demo("v5-rtl", "v5_usb_fs_bad", "Fault: unstuffed USB sets LCTERR",
         f"LRT1.STAT {f('v5_usb_fs_bad')['lrt1_stat']}, write-1-to-clear verified.", "fault")
    demo("v5-rtl", "v5_can_bad", "Fault: six equal CAN bits set LCTERR", f"LRT1.STAT {f('v5_can_bad')['lrt1_stat']}.", "fault")
    audits = {n: s for n, s in summaries.items() if n.startswith("v5_audit_")}
    require(len(audits) == 4, f"expected 4 audit runs, got {len(audits)}")
    for n, s in audits.items():
        out.append(row("v5-rtl", "Audit counterexample: " + n[len("v5_audit_"):].replace("_", " "), "PASS",
                       f"RTL behaviour is normative; model corrected to match (SPEC 14.7). {s['cycles']:,} RTL cycles, "
                       "0 pin mismatches.", f"{RTL}/{n}_summary.json", v5rev, "audit"))
    out.append(row("v5-rtl", "Option B v5 features and audits", "PASS",
                   "32 passed, 2 deselected (nominal NEC), 9/9 wire-mutation negative controls rejected.",
                   option_b_v5_log, v5rev, "suite"))

    build_v4_regressions(out)

    # 50-family sigrok campaign with the 4-case re-run overlaid
    summary = read_json(SIGROK_SUMMARY)
    run1 = read_json(SIGROK_RUN1)["cases"]
    fix4 = read_json(SIGROK_FIX4)["cases"]
    require(set(fix4) == {"can", "swd", "midi_program", "dali_forward"} and all(v["status"] == "PASS" for v in fix4.values()),
            "unexpected content in the 4-case sigrok re-run")
    quoted(EVIDENCE_MD, "**20/50** campaign families `PASS`", "**3** `DECODER_LIMIT`", "**27** `NO_SIGROK_DECODER`")
    gate = set(re.findall(r"^\| `([a-z0-9_]+)` \| pass \| pass \| pass \| pass \| pass \|", read(V2_CAMPAIGN), re.M))
    require(len(gate) == 15, f"expected 15 v2 gate/SDF cases, got {len(gate)}")
    counts = {}
    for fam, d in summary["families"].items():
        status, vectors = d["status"], d["vectors"]
        rerun = fam in fix4
        if rerun:
            require(status == "VECTOR_LIMIT", f"{fam}: re-run family was {status}")
            status = "PASS"
        counts[status] = counts.get(status, 0) + 1
        cases = [fix4[v] if v in fix4 else run1.get(v, {}) for v in vectors]
        has_rtl = [("rtl" in c.get("sources", {})) for c in cases]
        sim = "model and full-chip RTL" if all(has_rtl) else "RTL for some vectors" if any(has_rtl) else "model VCD only in this sigrok run"
        result = {"PASS": f"sigrok decode matches ({sim}).",
                  "DECODER_LIMIT": f"Decoder cannot express the vector ({sim}). Not counted as a pass.",
                  "NO_SIGROK_DECODER": f"No libsigrokdecode decoder ({sim}). No external-oracle claim."}[status]
        if rerun:
            result += " Passed after a test-vector fix; only this family was re-run."
        if any(v in gate for v in vectors):
            result += " Also v2 (r4b netlist) RTL, gate and SDF playback."
        out.append(row("campaign", fam, status, result, SIGROK_FIX4 if rerun else SIGROK_SUMMARY, "1b9257d + test work, 2026-12-07",
                       "protocol" if d["published"] else "original protocol"))
    require(counts == {"PASS": 20, "DECODER_LIMIT": 3, "NO_SIGROK_DECODER": 27}, f"campaign counts {counts}")

    quoted(EVIDENCE_MD, "+1.463 ns slow", "214 selected cases passed", "Tiny Tapeout precheck and gate smoke passed",
           "The arbiter and write stage match the specification")
    for name, result in (
            ("v4 extracted STA at 16.667 ns", "Setup slack +6.467 / +1.463 / +5.753 ns (fast / slow / typ); hold met. Build v4feature45. The separate template-CI run differs: see Pending."),
            ("v4 routed DRC, LVS, antenna, precheck", "Zero reported violations; Tiny Tapeout precheck and gate smoke passed."),
            ("v4 routed gate and SDF simulation", "214 selected cases passed. SDF omits SRAM and interconnect delays."),
            ("Lean proof of the v4 configuration write port", "Arbiter, write stage, host strobe and address decode, RTL b7b4068 (Yosys adapter trusted).")):
        out.append(row("v4-qual", name, "PASS", result, EVIDENCE_MD, "v4", "physical/formal"))

    quoted(GDS_REPORT, "**−2.016**", "PSM-0069", "**(b) `dlhrq_1` = 2462**",
           "**Chip area 359574.1632 µm²**", "All 11 `md2_freeze_ff` instances survive")
    lockstep_summary = quoted(f"{OPTION_B}/lockstep_v2_optb/summary.txt", "27/27 PASSED", "16 serial + 4 + 4 + 3",
                              _INPUTS["src/md2_line.v"])
    out.append(row("v5-rtl", "Option B v2 to v4 lockstep", "PASS", "27/27 passed (16 serial + 4+4+3 sharded).",
                   lockstep_summary, v5rev, "suite"))
    quoted(GDS_REPORT, "`lint.log` | 3 passed", "`xinit.log` | 25 passed", "`cfgsplit_cdc.log` | 14 passed",
           "`mutate_v3_stdout.log` | 11/11 mutants KILLED")
    out.append(row("v5-rtl", "Option B lint, power-up, CDC and mutation tests", "PASS",
                   "Verilator lint 3 passed, 0 %Warning. Config split/CDC 14 passed. xinit 25/25, including inventory "
                   "and 24 power-up simulations. mutate_v3.py killed 11/11 mutants.", GDS_REPORT, v5rev, "structural/rtl"))
    out.append(row("v5-rtl", "Option B model and replay tests", "PASS",
                   "code/tests/md2 plus test_judge_replay.py passed 106. The cycle-model quick replay passed 7/7.",
                   EVIDENCE_MD, v5rev, "model"))
    build_nec_nominal(out)
    build_formal(out)
    build_physical(out)
    quoted(EVIDENCE_MD, "Whole-chip RTL-to-routed-netlist equivalence", "Silicon and RP2350 board bring-up")
    out.append(row("pending", "Whole-chip RTL-to-routed-netlist equivalence", "INCONCLUSIVE",
                   "Extracted 34/34 reset and input-synchronizer bits and 4/4 EQY partitions proved; full mapped "
                   "Yosys timed out at 300 s and EQY hit Windows stack overflow 0xC00000FD.",
                   RTL_EQ_REPORT, "7784a2f, CI 48204384969, 2026-12-09", "formal"))
    out.append(row("pending", "Silicon and RP2350 board measurements", "PENDING",
                   "Fabricated silicon and RP2350 demo-board measurements are pending ahead of the 2027-01-18 deadline.",
                   EVIDENCE_MD, v5rev, "gap"))
    return out, {"scenarios": len(demos), "cycles": total, "audits": len(audits), "campaign": counts}


# =============================================================================== assembly
def build() -> dict:
    _INPUTS.clear()
    lct, binds = build_lct()
    waves = build_waves(binds)
    evidence, totals = build_evidence()
    quoted(SPEC, "Configuration latch bits grow from 2,112 to 2,468")
    quoted(GDS_REPORT, "7784a2f1d828ac9f0e740e230b5fe8f9f139b10d", "Icarus Verilog 14.0 (devel)")
    quoted(EVIDENCE_MD, "sigrok-cli 0.8.0-git-f44dd91")
    return {
        "meta": {"clock_hz": 60_000_000, "cycle_ps": 16667, "head": "7784a2f",
                 "tree": "Option B (7784a2f)",
                 "run": "2026-12-09",
                 "icarus": "Icarus Verilog 14.0 (devel)", "sigrok": "sigrok-cli 0.8.0-git-f44dd91",
                 "inputs": dict(sorted(_INPUTS.items()))},
        "arch": {"latch_bits": 2468, "latch_cells": 2462},
        "totals": totals, "lct": lct, "waves": waves, "tiers": TIERS, "evidence": evidence,
    }


def render(template: str, data: dict) -> str:
    blob = json.dumps(data, ensure_ascii=True, separators=(",", ":")).replace("<", "\\u003c")
    require(len(BLOCK.findall(template)) == 1, "the page must contain exactly one studio-data script block")
    page = BLOCK.sub(lambda m: m[1] + "\n" + blob + "\n" + m[3], template)
    require(not re.search(r"https?://", page), "external URL in the page")
    require(not re.search(r"[A-Za-z]:(\\\\|/)Users", page), "absolute user path in the page")
    return page


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="update docs/studio/index.html (default)")
    mode.add_argument("--check", action="store_true", help="exit 1 if the page is out of date; write nothing")
    ap.add_argument("--out", type=Path, help="write to (or check) this file instead")
    args = ap.parse_args(argv)
    require(PAGE.is_file(), f"missing page template {PAGE.relative_to(ROOT).as_posix()}")
    template = PAGE.read_text(encoding="utf-8")
    data = build()
    page = render(template, data)
    target = args.out or PAGE
    summary = (f"{len(data['lct']['presets'])} LCT presets, {len(data['lct']['golden'])} golden traces, "
               f"{len(data['waves'])} waveforms, {len(data['evidence'])} evidence rows, "
               f"{len(data['meta']['inputs'])} inputs, {len(page.encode())} bytes")
    if args.check:
        current = target.read_text(encoding="utf-8") if target.is_file() else ""
        if current != page:
            print(f"OUT OF DATE: {target} differs from the repository evidence; run with --write")
            return 1
        print(f"OK: {target} is up to date ({summary})")
        return 0
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(page, encoding="utf-8", newline="\n")
    print(f"wrote {target} ({summary})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
