"""Independent decoding of Metronome pin traces with the real sigrok-cli.

    python -m pytest code/tests/sigrok -v

One session-wide run captures fresh cycle-model and full-chip Icarus traces in parallel (SPI boot at clk/16), then
each test asserts one part of the recorded result.  Expect tens of minutes: the IR and DALI frames are over a
million chip cycles each.

    SIGROK_OUT=<new dir>  keep VCDs, logs and manifest.json there (default: a pytest temporary directory)
    SIGROK_WORKERS=<n>    parallel captures (default 10)
"""
from __future__ import annotations

import os
from pathlib import Path

import pytest

import run_sigrok as rs
import vcd_export as vx

pytestmark = pytest.mark.skipif(not (rs.SIGROK.is_file() and (vx.OSS / "bin" / "iverilog.exe").is_file()),
                                reason="needs sigrok-cli and the OSS CAD Suite")

# Protocols that must be exercised on a fresh full-chip RTL capture.
RTL_REQUIRED = ["uart", "spi_mode0", "i2c_100k", "usb_ls", "can", "jtag", "swd", "ps2", "i2s_philips",
                "dmx512_slot", "lin_header", "midi_program", "mdio_c22", "nec_repeat", "dali_forward", vx.BRIDGE]


@pytest.fixture(scope="session")
def manifest(tmp_path_factory):
    out = Path(os.environ.get("SIGROK_OUT") or tmp_path_factory.mktemp("sigrok") / "run")
    return rs.run_all(out, workers=int(os.environ.get("SIGROK_WORKERS", "10")))


def _case(manifest, name):
    result = manifest["cases"][name]
    assert not result.get("error"), result["error"]
    return result


@pytest.mark.parametrize("name", list(rs.SPECS))
@pytest.mark.parametrize("source", ["model", "rtl"])
def test_decode(manifest, name, source):
    """PASS vectors decode to the exact fields; LIMIT vectors reproduce the recorded failure."""
    entry = _case(manifest, name)["sources"][source]
    assert entry["decodes"], f"{name}: no sigrok decode ran"
    for record in entry["decodes"]:
        assert record["ok"], record.get("error")


@pytest.mark.parametrize("name", [n for n, s in rs.SPECS.items() if s.diagnostics])
@pytest.mark.parametrize("source", ["model", "rtl"])
def test_limit_cause(manifest, name, source):
    """The trimmed or edited diagnostic decodes fully, demonstrating the stated cause of the limit."""
    records = _case(manifest, name)["sources"][source]["diagnostics"]
    assert records
    for record in records:
        assert record["ok"], record.get("error")


@pytest.mark.parametrize("label", list(rs.NEGATIVES))
def test_negative_control(manifest, label):
    result = _case(manifest, rs.NEGATIVES[label]["case"])["negative_controls"][label]
    assert result["ok"], result.get("error")
    assert result["source"] == "rtl"


@pytest.mark.parametrize("label", list(rs.BLIND_SPOTS))
def test_documented_blind_spot(manifest, label):
    """sigrok does not flag this corruption; the test keeps the report's statement true."""
    result = _case(manifest, rs.BLIND_SPOTS[label]["case"])["blind_spots"][label]
    assert result["ok"], result.get("error")


@pytest.mark.parametrize("name", list(rs.RAW_BITS))
@pytest.mark.parametrize("source", ["model", "rtl"])
def test_raw_bits_without_native_decoder(manifest, name, source):
    record = _case(manifest, name)["sources"][source]["raw_bit_read"]
    assert record["ok"], record.get("error")


@pytest.mark.parametrize("name", vx.all_cases())
def test_model_vcd_exported(manifest, name):
    entry = _case(manifest, name)["sources"]["model"]
    assert entry["vcd_sha256"]


@pytest.mark.parametrize("name", RTL_REQUIRED)
def test_required_rtl_capture(manifest, name):
    entry = _case(manifest, name)["sources"]["rtl"]
    assert entry["pins_identical_to_model_cycles"] == manifest["cases"][name]["cycles"]


def test_family_classification(manifest):
    summary = rs.summarize(manifest)
    assert summary["families_total"] == 50
    assert summary["campaign_vectors"] == 54
    assert summary["family_status_counts"] == {"PASS": 20, "DECODER_LIMIT": 3, "NO_SIGROK_DECODER": 27}
    assert (summary["published_without_decoder"], summary["original_without_decoder"]) == (10, 17)
    assert summary["failures"] == {}
