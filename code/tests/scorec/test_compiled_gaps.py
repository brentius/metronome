"""Independent protocol decoding and full-chip SPI-loaded pin lockstep."""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
import json
import os
from pathlib import Path
import shutil
import sys
import xml.etree.ElementTree as ET

import pytest

from harness import Chip, HM, IDLE, hostin, m, new_chip, scorec, stream_reg, stream_rewind
from metronome2.regs import errsum
from metronome2.spi import decode_read, read_frames, write_frames
from metronome2_tools.image import ctrl_addr, srt_addr, stream_addr

HERE = Path(__file__).resolve().parent
for path in (HERE.parent / "score_lib", HERE.parent / "lockstep_v2"):
    if str(path) not in sys.path:
        sys.path.insert(0, str(path))

import indep_more as ind
from libharness import lib_text
from rtl_sources import SRC, rtl_files
from test_library import NRZI


SCORES = {
    "hdlc": ("sender", "clk=O8 d=O9"),
    "nrzi": ("sender", "tx=O8"),
    "jtag": ("probe", "tck=O8 tms=O9 tdi=O10 tdo=P0"),
    "onewire": ("master", "dq=P0/O0"),
    "mdio": ("sta", "mdc=O8 mdio=P0/O0"),
    "swd": ("host", "swclk=O8 swdio=P0/O0"),
}
RTL_VECTORS = {
    "hdlc": (0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF),
    "nrzi": (0xB6,),
    "jtag": (0x5A, 0xC3),
    "onewire": (0x50, 0x05, 0x4B, 0x46, 0x7F, 0xFF, 0x0C, 0x10),
    "mdio": (2, 5, 7, 0xBEEF),
    "swd": (1, 1, 2, 1, 0xDEADBEEF),
}


def bits(word, width, msb=False):
    return [(word >> i) & 1 for i in (reversed(range(width)) if msb else range(width))]


def pack(wire_bits, msb=False):
    return bytes(sum(b << (7 - j if msb else j) for j, b in enumerate(wire_bits[i:i + 8]))
                 for i in range(0, len(wire_bits), 8))


@lru_cache(maxsize=None)
def compile_case(name, rate=None):
    role, bind = SCORES[name]
    return scorec.compile_score(NRZI if name == "nrzi" else lib_text(name), role, bind, rate_hz=rate)


@dataclass
class Frame:
    name: str
    values: tuple
    period: int
    beats: int
    mailbox: bytes
    tx: bytes = b""
    rx: tuple = ()
    peer: tuple = ()
    peer_first: int = 0
    bad: bool = False

    @property
    def shared(self):
        return self.name in ("onewire", "mdio", "swd")

    @property
    def rx_bytes(self):
        return pack(self.rx, msb=self.name == "mdio")

    @property
    def duration(self):
        return (self.beats + (14 if self.name == "swd" else 6)) * self.period

    def decode(self, pins, inputs):
        clock = [(uo >> 2) & 1 for uo, _, _ in pins]
        wire = [(out & 1) if oe & 1 else inp & 1 for (_, out, oe), inp in zip(pins, inputs)]
        data = [(uo >> 3) & 1 for uo, _, _ in pins]
        if self.name == "hdlc":
            observed = ind.hdlc_bits(clock, data)
            payload = bytes(self.values)
            assert observed == ind.hdlc_encode(payload, stuff_tail=False)
            frames, errors = ind.hdlc_decode(observed)
            if ind.hdlc_encode(payload) == observed:
                assert frames == [(payload, True)] and not errors
            else:
                assert frames != [(payload, True)] or errors
            return {"payload": list(payload), "g6": bool(errors), "bits": len(observed)}
        if self.name == "nrzi":
            start = clock.index(0)
            samples = [clock[start + self.period // 2 + i * self.period] for i in range(10)]
            assert samples[0] == 0 and samples[-1] == 1
            assert all(clock[i] for i in range(start + self.period * 10, len(clock)))
            value = sum((samples[i] == samples[i + 1]) << i for i in range(8))
            assert value == self.values[0]
            return {"data": value}
        if self.name == "jtag":
            tdi = [(uo >> 4) & 1 for uo, _, _ in pins]
            scan, = ind.jtag_decode(clock, data, tdi, list(inputs))
            assert scan["tdi"] == bits(self.values[0], 8) + [0]
            assert scan["tdo"][:8] == bits(self.values[1], 8)
            assert scan["path"] == ["CapDR"] + ["ShDR"] * 9 + ["Ex1DR", "UpdDR", "RTI"]
            return scan
        if self.name == "onewire":
            scale = 4800 / self.period
            transaction, = ind.onewire_decode(wire, scale=scale)
            assert not transaction["errors"], transaction
            assert 480 <= transaction["reset_us"] <= 640
            assert transaction["presence"] is not None
            assert transaction["bytes"] == [0xCC, 0xBE, *self.values, ind.crc8_maxim(bytes(self.values)) ^ self.bad]
            return transaction
        rises = [i for i in range(1, len(clock)) if clock[i] and not clock[i - 1]]
        assert len(rises) == self.beats
        # The controller releases the data pin through every peer-driven bit.
        assert all(not pins[rises[k]][2] & 1 for k in range(self.peer_first, self.peer_first + len(self.peer)))
        if self.name == "mdio":
            op, phy, reg, word = self.values
            got, = ind.mdio_decode(clock, wire)
            assert got == {"op": "read" if op == 2 else "write", "phy": phy, "reg": reg, "ta": [1, 0], "data": word}
            if op == 2:
                assert not pins[rises[46]][2] & 1
            return got
        apndp, rnw, addr, ack, word = self.values
        got, = ind.swd_decode(clock, wire)
        want = {"apndp": apndp, "rnw": rnw, "a": addr, "ack": {1: "OK", 2: "WAIT", 4: "FAULT"}[ack],
                "errors": ["data parity"] if self.bad else []}
        if ack == 1:
            want["data"] = word
        assert got == want
        for k in [8] + ([45 if rnw else 12] if ack == 1 else []):
            assert wire[rises[k]] == 1 and not pins[rises[k]][2] & 1
        return got


def frame(name, values, rate=None, bad=False):
    compiled = compile_case(name, rate)
    period = int(compiled.ctx.clk.period)
    if name == "hdlc":
        return Frame(name, values, period, len(ind.hdlc_encode(bytes(values), stuff_tail=False)),
                     bytes(values[:2]), bytes(values[2:]))
    if name == "nrzi":
        return Frame(name, values, period, 10, bytes(values))
    if name == "jtag":
        tdi, tdo = values
        rx = tuple(bits(tdo, 8))
        return Frame(name, values, period, 20, b"\x01", bytes([tdi]), rx, rx, 9)
    if name == "onewire":
        rx = tuple(b for byte in (*values, ind.crc8_maxim(bytes(values)) ^ bad) for b in bits(byte, 8))
        return Frame(name, values, period, 99, b"\x01", rx=(1, 0, *rx), peer=rx, bad=bad)
    if name == "mdio":
        op, phy, reg, word = values
        tx = bits(op, 2, True) + bits(phy, 5, True) + bits(reg, 5, True)
        rx = (0, *bits(word, 16, True)) if op == 2 else ()
        if op == 1:
            tx += bits(word, 16, True)
        return Frame(name, values, period, 64, b"\x01", pack(tx, True), rx, rx, 47)
    apndp, rnw, addr, ack, word = values
    tx = [apndp, rnw, *bits(addr, 2)]
    payload = bits(word, 32)
    rx = bits(ack, 3)
    if ack == 1 and rnw:
        rx += payload + [(sum(payload) % 2) ^ bad]
    if ack == 1 and not rnw:
        tx += payload
    return Frame(name, values, period, 46 if ack == 1 else 12, b"\x01", pack(tx),
                 tuple(rx), tuple(rx), 9, bad)


class Peer:
    """Protocol peer with stable data before each clock rise, or timed 1-Wire pulls after reset."""
    def __init__(self, case):
        self.case = case
        self.clock = 0
        self.rises = 0
        self.reset_low = 0
        self.release = None

    def step(self, cycle, last):
        f = self.case
        uo, out, oe = last
        if f.name == "onewire":
            master_low = bool(oe & 1 and not out & 1)
            if master_low:
                self.reset_low += 1
            else:
                if self.reset_low >= 6 * f.period:
                    self.release = cycle
                self.reset_low = 0
            peer_low = False
            if self.release is not None:
                delta = cycle - self.release
                # 58 us delay, 80 us low; command slots follow the two presence slots.
                presence = 29 * f.period // 40
                peer_low = presence <= delta < presence + f.period
                i, offset = divmod(delta - 18 * f.period, f.period)
                if 0 <= i < len(f.peer) and not f.peer[i]:
                    peer_low |= offset < 3 * f.period // 4
            return int(not (master_low or peer_low)), int(not peer_low)
        clock = (uo >> 2) & 1
        if clock and not self.clock:
            self.rises += 1
        self.clock = clock
        i = self.rises - clock - f.peer_first
        external = f.peer[i] if 0 <= i < len(f.peer) else int(f.shared)
        return (out & external & 1 if f.shared and oe & 1 else external), external


def run_model(name, values, rate=None, bad=False):
    f = frame(name, values, rate, bad)
    chip = new_chip(compile_case(name, rate))
    if f.tx:
        chip.backdoor_write(HM["DATA_BASE"], f.tx)
        stream_reg(chip, 0, "LEN", len(f.tx), 2)
        stream_rewind(chip, 0)
    peer, last = Peer(f), (0, 0, 0)
    pending = iter(f.mailbox)
    pins, external = [], []
    for cycle in range(f.duration):
        uio, witness = peer.step(cycle, last)
        if cycle >= 2 * f.period and not chip.host.INV:
            byte = next(pending, None)
            if byte is not None:
                hostin(chip, byte)
        last = chip.step(IDLE, uio)
        pins.append(last)
        external.append(witness)
    assert errsum(chip) == 0
    assert bool(chip.flags.F & 0x8000) == bad
    if f.rx:
        s = chip.mem.streams[1]
        assert chip.mem.data[0x400:0x400 + len(f.rx_bytes)] == f.rx_bytes
        assert (s.POS, s.BIDX) == (len(f.rx_bytes), 0)
    return f.decode(pins[2 * f.period:], external[2 * f.period:])


def _spi_run(f, compiled):
    steps = [(IDLE, 0)] * 10 + [(IDLE, 1)] * 8
    for addr, data, _ in compiled.writes():
        steps.extend((ui, 1) for ui in write_frames(addr, data, half_period=8))
    writes = []
    if f.tx:
        writes.extend([(HM["DATA_BASE"], f.tx), (stream_addr(0, "LEN"), len(f.tx).to_bytes(2, "little")),
                       (srt_addr(0, "CTL"), b"\x01")])
    for addr, data in writes:
        steps.extend((ui, 1) for ui in write_frames(addr, data, half_period=8))
    steps.extend([(IDLE, 1)] * (2 * f.period + 32))
    start = len(steps)
    for byte in f.mailbox:
        steps.extend((ui, 1) for ui in write_frames(ctrl_addr("HOSTIN"), bytes([byte]), half_period=8))
    steps.extend([(IDLE, 1)] * f.duration)
    reads = []
    flags = HM["DBG_BASE"] + next(off for off, r in m.HOST_BLOCKS["DBG"][3].items() if r[0] == "FLAGS")
    for addr, want in [(ctrl_addr("ERRSUM"), b"\x00"), (flags, b"\x00\x00"),
                       (HM["DATA_BASE"] + 0x400, f.rx_bytes),
                       (srt_addr(1, "POSL"), bytes([len(f.rx_bytes), 0]) if f.rx else b"")]:
        if want:
            transaction = read_frames(addr, len(want), half_period=8)
            reads.append((len(steps) - start, transaction, want))
            steps.extend((ui, 1) for ui in transaction)
    return steps, start, reads


if os.environ.get("SCOREC_GAPS_RTL_CASE"):
    import cocotb
    from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge, Timer
    from lockstep_tb import zero_srams

    async def _clock(dut):
        dut.clk.value = 0
        while True:
            await Timer(8333, unit="ps")
            dut.clk.value = 1
            await Timer(8334, unit="ps")
            dut.clk.value = 0

    @cocotb.test()
    async def compiled_role_lockstep(dut):
        name = os.environ["SCOREC_GAPS_RTL_CASE"]
        raw = Path(os.environ["SCOREC_GAPS_RTL_RAW"])
        rate = int(os.environ["SCOREC_GAPS_ONEWIRE_RATE"]) if (
            name == "onewire" and "SCOREC_GAPS_ONEWIRE_RATE" in os.environ) else None
        compiled = compile_case(name, rate)
        f = frame(name, RTL_VECTORS[name], rate)
        steps, start, reads = _spi_run(f, compiled)
        model, peer = Chip(), Peer(f)
        dut.ui_in.value = IDLE
        dut.uio_in.value = 0
        dut.rst_n.value = 0
        dut.ena.value = 1
        zero_srams(dut)
        cocotb.start_soon(_clock(dut))
        last = (0, 0, 0)
        pins, external, inputs = [], [], bytearray()
        mismatches, first = 0, None
        for cycle, (ui, rst) in enumerate(steps):
            await FallingEdge(dut.clk)
            uio, witness = peer.step(cycle, last)
            dut.ui_in.value, dut.uio_in.value, dut.rst_n.value = ui, uio, rst
            expected = model.step(ui, uio, rst)
            await RisingEdge(dut.clk)
            await ReadOnly()
            actual = tuple(int(p.value) if p.value.is_resolvable else None
                           for p in (dut.uo_out, dut.uio_out, dut.uio_oe))
            if cycle >= 10 and actual != expected:
                mismatches += 1
                if first is None:
                    first = cycle, actual, expected
            last = actual if None not in actual else expected
            inputs.extend((ui, uio, rst))
            if cycle >= start:
                pins.append(last)
                external.append(witness)
            if cycle in (10, start) or cycle % 100_000 == 99_999:
                dut._log.info("%s: completed cycle %d of %d", name, cycle, len(steps))
        raw.joinpath(f"{name}.stimulus.bin").write_bytes(inputs)
        raw.joinpath(f"{name}.transaction-pins.bin").write_bytes(bytes(v for cycle in pins for v in cycle))
        raw.joinpath(f"{name}.peer.bin").write_bytes(bytes(external))
        raw.joinpath(f"{name}.mas").write_text(compiled.mas, encoding="utf-8")
        assert mismatches == 0, (mismatches, first)
        assert errsum(model) == 0 and model.flags.F == 0
        for pos, request, want in reads:
            assert bytes(decode_read(request, pins[pos:pos + len(request)], len(want))) == want
        decoded = f.decode(pins, external)
        details = {"simulated_cycles": len(steps), "compared_cycles": len(steps) - 10, "pin_mismatches": mismatches,
                   "transaction_start": start, "clock_period_ps": 16667, "host_spi_half_period_cycles": 8,
                   "beat_cycles": f.period, "vector": f.values, "errsum": 0, "flags": 0, "rx_hex": f.rx_bytes.hex(),
                   "independent_decode": decoded, "fit": compiled.report}
        raw.joinpath(f"{name}.checked.json").write_text(json.dumps(details, indent=2) + "\n", encoding="utf-8")


@pytest.fixture(scope="module")
def gap_rtl(tmp_path_factory):
    if shutil.which("iverilog") is None:
        pytest.skip("full-chip Score lockstep needs Icarus on PATH")
    from cocotb_tools.runner import get_runner
    build = tmp_path_factory.mktemp("scorec_gaps_icarus")
    runner = get_runner("icarus")
    files, defines = rtl_files(ihp_sram=True)
    runner.build(sources=files, hdl_toplevel="tt_um_brentius_metronome", build_dir=build, includes=[SRC],
                 defines=defines, timescale=("1ns", "1ps"), log_file=build / "build.log")
    return runner, build


@pytest.mark.parametrize("name", list(RTL_VECTORS))
def test_compiled_gap_full_chip(name, gap_rtl):
    runner, build = gap_rtl
    raw = Path(os.environ.get("SCOREC_GAPS_EVIDENCE", build))
    raw.mkdir(parents=True, exist_ok=True)
    xml = runner.test(hdl_toplevel="tt_um_brentius_metronome", test_module=Path(__file__).stem,
                      build_dir=build, test_dir=build, log_file=raw / f"{name}.icarus.log",
                      extra_env={"SCOREC_GAPS_RTL_CASE": name, "SCOREC_GAPS_RTL_RAW": str(raw)},
                      results_xml=str(build / f"{name}.xml"))
    tests = ET.parse(xml).findall(".//testcase")
    shutil.copyfile(xml, raw / f"{name}.cocotb.xml")
    assert len(tests) == 1 and tests[0].find("failure") is None and tests[0].find("error") is None
    assert tests[0].find("skipped") is None
