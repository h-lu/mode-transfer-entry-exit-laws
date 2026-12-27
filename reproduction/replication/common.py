#!/usr/bin/env python3
"""Utilities for the floating-point comparisons in the article."""
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"


def write_rows(folder, name, rows):
    folder.mkdir(parents=True, exist_ok=True)
    with (folder / f"{name}.csv").open("w", encoding="utf-8", newline="") as stream:
        w = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def compare(first, second, fields):
    return {k + "_diff": abs(float(first[k] - second[k])) for k in fields}
