"""Run unmodified OpenOCD against either cycle model or live RTL pins."""
from __future__ import annotations

import csv
from itertools import batched, repeat
import json
import re
import subprocess
from pathlib import Path
from time import perf_counter

from bridge import COMMAND_CYCLES, RemoteBitbang, listen
from metronome2 import Chip, m, spi
from metronome2_tools.asm import assemble_text
from metronome2_tools.image import ctrl_addr, host_writes, spi_streams

ROOT = Path(__file__).resolve().parents[3]
PROGRAM = ROOT / 'code/host2/examples/jtag_tap.mas'
IDCODE = 0x4D455401
BAD_IDCODE = 0x12345678
SPI_HALF = 8
TDO_MASK = 1 << 2
BATCH_CYCLES = 256

SCANS = (
    ('idcode', 'irscan metronome.tap 0x1; drscan metronome.tap 32 0x00000000', IDCODE),
    ('bypass', 'irscan metronome.tap 0xF; drscan metronome.tap 8 0xA5', 0x4A),
    ('user_initial', 'irscan metronome.tap 0x2; drscan metronome.tap 32 0xCAFEBABE', 0),
    ('user_first', 'drscan metronome.tap 32 0x12345678', 0xCAFEBABE),
    ('user_second', 'drscan metronome.tap 32 0x0', 0x12345678),
    # Resume the IR from pause and shift a zero, turning the partially loaded 0x3 into 0x1.
    ('resumed_ir', 'irscan metronome.tap 0x3 -endstate IRPAUSE; pathmove IRPAUSE IREXIT2 IRSHIFT; '
                   'pathmove IRSHIFT IREXIT1 IRUPDATE RUN/IDLE; drscan metronome.tap 32 0', IDCODE),
    ('paused_dr', 'irscan metronome.tap 0x2 -endstate IRPAUSE; pathmove IRPAUSE IREXIT2 IRUPDATE RUN/IDLE; '
                   'drscan metronome.tap 28 0xfffffff -endstate DRPAUSE', 0),
    ('resumed_dr', 'pathmove DRPAUSE DREXIT2 DRSHIFT; drscan metronome.tap 4 0xa', 0),
    ('user_after_reset', 'pathmove RESET; irscan metronome.tap 0x2; drscan metronome.tap 32 0', 0xAFFFFFFF),
)


class CycleChip:
    def __init__(self, rtl):
        self.model = Chip()
        self.rtl = rtl
        self.cycles = 0
        self.compared = 0
        self.outputs = (0, 0, 0)

    def step(self, frames):
        outputs = []
        model_step = self.model.step
        for batch in batched(frames, BATCH_CYCLES):
            if self.rtl is not None:
                self.rtl.drive(batch)
            expected = [tuple(model_step(*pins)) for pins in batch]
            if self.rtl is None:
                observed = expected
            else:
                observed = self.rtl.sample(len(batch))
                for offset, ((ui, uio, rst_n), want, got) in enumerate(zip(batch, expected, observed, strict=True)):
                    if rst_n:
                        self.compared += 1
                        assert got == want, (f'cycle {self.cycles + offset}: ui={ui:#04x}, uio={uio:#04x}, '
                                             f'RTL uo/uio/oe={got}, model={want}')
            self.cycles += len(batch)
            self.outputs = observed[-1]
            outputs.extend(observed)
        return outputs

    def boot(self, evidence):
        self.step(repeat((spi.IDLE, 0, 0), 4))
        self.step(repeat((spi.IDLE, 0, 1), 8))
        program = assemble_text(PROGRAM.read_text(encoding='utf-8'), PROGRAM.name)
        transactions = spi_streams(host_writes(program))
        (evidence / 'boot.spi.json').write_text(json.dumps([tx.hex() for tx in transactions], indent=2) + '\n',
                                               encoding='utf-8')
        for tx in transactions:
            addr = int.from_bytes(tx[1:3], 'big')
            data = tx[3:]
            self.step((ui, 0, 1) for ui in spi.write_frames(addr, data, SPI_HALF))
        return [len(program.words(core)) for core in range(2)]

    def tick_jtag(self, pins, cycles):
        outputs = self.step(repeat((spi.IDLE, pins, 1), cycles))
        return [int(bool(uo & TDO_MASK)) for uo, _, _ in outputs]

    def read_status(self, pins, evidence):
        assert ctrl_addr('ID') + 1 == ctrl_addr('ERRSUM')
        frames = spi.read_frames(ctrl_addr('ID'), 2, SPI_HALF)
        first_cycle = self.cycles
        outputs = self.step((ui, pins, 1) for ui in frames)
        with (evidence / 'status.spi.csv').open('w', newline='') as trace:
            rows = csv.writer(trace)
            rows.writerow(('chip_cycle', 'ui_in', 'uio_in', 'miso'))
            rows.writerows((first_cycle + i, ui, pins, uo & 1)
                           for i, (ui, (uo, _, _)) in enumerate(zip(frames, outputs, strict=True)))
        return spi.decode_read(frames, outputs, 2)


def openocd_args(binary, port, expected_id, operations):
    commands = [
        'gdb_port disabled; tcl_port disabled; telnet_port disabled',
        'adapter driver remote_bitbang',
        f'remote_bitbang host 127.0.0.1; remote_bitbang port {port}',
        'reset_config none',
        f'jtag newtap metronome tap -irlen 4 -ircapture 0x1 -irmask 0xf -expected-id {expected_id:#010x}',
        'init; scan_chain',
        *operations,
        'shutdown',
    ]
    return [binary] + [arg for command in commands for arg in ('-c', command)]


def session(adapter, binary, evidence, label, expected_id, operations):
    with listen() as server:
        argv = openocd_args(binary, server.getsockname()[1], expected_id, operations)
        (evidence / f'{label}.argv.json').write_text(json.dumps(argv, indent=2) + '\n', encoding='utf-8')
        log = evidence / f'{label}.openocd.log'
        start_cycle = adapter.cycles
        with log.open('wb') as output, (evidence / f'{label}.wire.csv').open('w', newline='') as trace:
            with subprocess.Popen(argv, stdout=output, stderr=subprocess.STDOUT) as process:
                try:
                    peer, _ = server.accept()
                    with peer:
                        disconnect = adapter.serve(peer, trace)
                    code = process.wait(timeout=10)
                except TimeoutError as error:
                    raise RuntimeError(f'OpenOCD remote_bitbang timed out. See {log}\n'
                                       f'{log.read_text(encoding="utf-8", errors="replace")}') from error
                finally:
                    if process.poll() is None:
                        process.kill()
    transcript = log.read_text(encoding='utf-8', errors='replace')
    return code, transcript, {'exit_code': code, 'disconnect': disconnect, 'cycles': adapter.cycles - start_cycle}


def exercise(binary, evidence, rtl=None):
    start = perf_counter()
    chip = CycleChip(rtl)
    program_words = chip.boot(evidence)
    boot_cycles = chip.cycles
    adapter = RemoteBitbang(chip.tick_jtag, int(bool(chip.outputs[0] & TDO_MASK)))

    # Compare the ID OpenOCD actually discovered as well as checking its native diagnostics.
    require_id = 'if {[jtag cget metronome.tap -idcode] != %s} { shutdown error }'
    operations = [require_id % f'{IDCODE:#x}']
    for label, command, _ in SCANS:
        select, _, scan = command.rpartition('; ')
        operations.append(f'{select}; echo "{label}=[{scan}]"' if select else f'echo "{label}=[{command}]"')
    code, transcript, positive = session(adapter, binary, evidence, 'positive', IDCODE, operations)
    assert code == 0 and positive['disconnect'] == 'Q', transcript
    assert re.search(r'metronome\.tap.*0x4d455401.*0x4d455401', transcript), transcript
    assert 'Error:' not in transcript, transcript
    scanned = dict(re.findall(r'^([a-z_]+)=([0-9a-f]+)\s*$', transcript, re.MULTILINE | re.IGNORECASE))
    for label, _, expected in SCANS:
        assert label in scanned and int(scanned[label], 16) == expected, transcript
    positive['scan_results'] = scanned

    code, transcript, negative = session(adapter, binary, evidence, 'negative', BAD_IDCODE,
                                         [require_id % f'{BAD_IDCODE:#x}'])
    assert code != 0 and negative['disconnect'] == 'Q', transcript
    assert re.search(r'^(?:Warn|Error)[^\n]*UNEXPECTED[^\n]*0x4d455401', transcript,
                     re.IGNORECASE | re.MULTILINE), transcript
    assert re.search(r'expected[^\n]*0x12345678', transcript, re.IGNORECASE), transcript

    spi_id, errsum = chip.read_status(adapter.pins, evidence)
    assert spi_id == (0xA0 | m.VERSION), f'host interface ID read over SPI MISO: {spi_id:#04x}'
    assert errsum == 0, f'ERRSUM read over SPI MISO: {errsum:#04x}'
    assert not chip.model.contract_violations, chip.model.contract_violations
    assert adapter.tdo_edges, 'no TDO transitions measured'
    assert all(tck == 0 and delay is not None and 0 <= delay <= 4
               for _, tck, delay, _ in adapter.tdo_edges), adapter.tdo_edges
    if rtl is not None:
        assert chip.compared == chip.cycles - 4

    with (evidence / 'tdo_edges.csv').open('w', newline='') as trace:
        rows = csv.writer(trace)
        rows.writerow(('jtag_cycle', 'tck', 'cycles_since_tck_fell', 'tdo'))
        rows.writerows(adapter.tdo_edges)
    metrics = {
        'program_words': program_words, 'reset_asserted_cycles': 4, 'boot_cycles': boot_cycles,
        'chip_cycles': chip.cycles, 'rtl_compared_cycles': chip.compared,
        'rtl_pin_mismatches': 0 if rtl is not None else None,
        'spi_id': spi_id, 'spi_errsum': errsum, 'model_contract_violations': len(chip.model.contract_violations),
        'spi_readback_cycles': chip.cycles - boot_cycles - adapter.cycles,
        'command_cycles': COMMAND_CYCLES, 'tdo_transitions': len(adapter.tdo_edges),
        'tdo_falling_edge_delays': sorted({edge[2] for edge in adapter.tdo_edges}),
        'positive': positive, 'negative': negative, 'wall_seconds': round(perf_counter() - start, 3),
    }
    (evidence / 'metrics.json').write_text(json.dumps(metrics, indent=2) + '\n', encoding='utf-8')
