"""Shared command line for the certificate scripts.

Each script computes its output files from scratch. Without options it writes
them; with ``--check`` it compares them with the files in the repository and
changes nothing.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def dump_json(data, **options) -> str:
    return json.dumps(data, indent=2, **options) + "\n"


def run(outputs, message: str) -> None:
    """``outputs()`` returns {path relative to certificates/: text}."""
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true",
                        help="compare with the recorded files instead of writing them")
    arguments = parser.parse_args()
    for name, text in outputs().items():
        path = (HERE / name).resolve()
        if arguments.check:
            if path.read_text(encoding="utf-8") != text:
                raise SystemExit(f"DIFFERENT: {name}")
            print(f"identical: {name}")
        else:
            path.write_text(text, encoding="utf-8")
            print(f"written: {name}")
    print("Verified: " + message)
