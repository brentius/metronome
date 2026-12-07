"""Pack the digest fixture for manual clock replay, or decode its UO samples."""

import argparse
from pathlib import Path

from digest_fixture import frame_ok, readback, schedule, waveform


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("emit", "decode"))
    parser.add_argument("path", type=Path)
    parser.add_argument("--payload", type=lambda text: int(text, 0), default=0x55)
    parser.add_argument("--expect", type=lambda text: int(text, 0), help="check the decoded digest against this value")
    args = parser.parse_args()
    if not 0 <= args.payload <= 255:
        parser.error("--payload must be a byte")
    wave = waveform(args.payload)

    if args.operation == "emit":
        args.path.parent.mkdir(parents=True, exist_ok=True)
        with args.path.open("xb") as output:
            output.write(bytes(ui | (rst_n << 3) for ui, rst_n in wave))
        print(f"{len(wave)} clock steps written to {args.path}")
        return

    samples = args.path.read_bytes()
    if len(samples) != len(wave):
        parser.error(f"expected {len(wave)} samples, got {len(samples)}")
    pins = [(uo, 0, 0) for uo in samples]
    value = int.from_bytes(bytes(readback(pins, wave)), "little")
    print(f"MISR 0x{value:08X}")
    if not frame_ok(pins, schedule(wave)["settle"], args.payload):
        parser.error("UART frame differs from the fixture")
    print(f"UART 8N1 payload 0x{args.payload:02X}")
    if args.expect is not None and value != args.expect:
        parser.error(f"expected MISR 0x{args.expect:08X}")


if __name__ == "__main__":
    main()
