"""Locate optional campaign cases and import only the selected case modules."""

from importlib import import_module
from pathlib import Path

CASE_ROOT = Path(__file__).resolve().with_name("cases")


def _discover():
    cases = {}
    for path in sorted(CASE_ROOT.glob("*/*/encode.py")):
        folder = path.parent
        if folder.name in cases:
            raise ValueError(f"duplicate protocol case {folder.name!r}")
        cases[folder.name] = folder
    return cases


EXTENDED_CASES = _discover()


def load(name, component):
    folder = EXTENDED_CASES[name]
    module = ".".join(folder.relative_to(CASE_ROOT.parent).parts)
    return import_module(f"{module}.{component}")
