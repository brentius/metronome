"""Batched stdin/stdout pin transport for a live Icarus simulation."""
from itertools import batched, groupby
import json
import subprocess


class IcarusPins:
    def __init__(self, argv, evidence):
        self.argv = argv
        self.evidence = evidence

    def __enter__(self):
        (self.evidence / 'vvp.argv.json').write_text(json.dumps(self.argv, indent=2) + '\n', encoding='utf-8')
        with (self.evidence / 'vvp.log').open('wb') as log:
            self.process = subprocess.Popen(self.argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log)
        return self

    def __exit__(self, exc_type, _exc_value, _traceback):
        self.process.stdin.close()
        self.process.stdout.close()
        try:
            code = self.process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
            raise
        if exc_type is None and code != 0:
            raise RuntimeError(f'vvp exited with {code}. See {self.evidence / "vvp.log"}')

    def drive(self, batch):
        runs = [f'{ui:02x} {uio:02x} {rst_n} {sum(1 for _ in group)}\n'
                for (ui, uio, rst_n), group in groupby(batch)]
        payload = f'{len(runs)}\n' + ''.join(runs)
        self.process.stdin.write(payload.encode('ascii'))
        self.process.stdin.flush()

    def sample(self, count):
        raw = self.process.stdout.read(6 * count)
        if len(raw) != 6 * count:
            raise RuntimeError(f'vvp pin response was truncated: {raw!r}. See {self.evidence / "vvp.log"}')
        try:
            values = bytes.fromhex(raw.decode('ascii'))
        except ValueError:
            values = []
            for i in range(0, len(raw), 2):
                pin = raw[i:i + 2].lower()
                values.append(None if b'x' in pin or b'z' in pin else int(pin, 16))
        return list(batched(values, 3))
