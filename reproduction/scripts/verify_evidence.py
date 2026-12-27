#!/usr/bin/env python3
"""Match supplied computation files to a recorded clean run without rerunning it."""
from ast import literal_eval
from fractions import Fraction
import json
from pathlib import Path
from hashlib import sha256

ROOT = Path(__file__).resolve().parents[1]
REF = ROOT / "records/evidence"
DATA = ROOT / "replication/data"
MANIFEST = "33ab625b01a4e72cbdbe06ca27406beb0fb93746001097b382288714c2953313"
TRANSCRIPT = "3923c9f9d078c5bf5c233f52d72bee5d340a32115b4db3e66be26672f7d2f4b5"
BUNDLE = "d6f7da94736a276126ca08e1d7499a9192349affbe0119a9d979d47823e7943e"


def require(test, msg):
    if not test:
        raise ValueError(msg)


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def archives():
    old = REF / "previous-manifest.txt"
    report = REF / "previous-replay.log"
    require(digest(old) == MANIFEST and digest(report) == TRANSCRIPT, "Historical records")
    text = report.read_text(encoding="utf8")
    require("Manifest " + MANIFEST in text and
            "Replay matched all 62 files. Regenerated SHA-256 " + BUNDLE in text, "Run identity")
    run = text.split("---- replay ----\n")[1]
    require("Exact short-step checks passed for 12 linear tests and the vector cubic recurrence."
            in run, "Missing recurrence tests")
    return {name: sha for sha, name in (s.split("  ") for s in old.read_text().splitlines())}, run


def same_files(old):
    groups = [
        [n for n in old if n.startswith("replication/") and n.endswith(".py")],
        [n for n in old if n.startswith("replication/data/")],
        [n for n in old if n.startswith("paper/figures/")],
        ["requirements.txt"]]
    require(len(old) == 62 and list(map(len, groups)) == [8, 11, 3, 1], "Reference coverage")
    for group in groups:
        for n in group:
            require(digest(ROOT / n) == old[n], n)
    # The appendix letter in affine's docstring is the only change allowed.
    name = "scripts/check_recurrences.py"
    source = (ROOT / name).read_bytes()
    current = b"affine diagonal systems of Appendix K."
    previous = b"affine diagonal systems of Appendix F."
    require(source.count(current) == 1, "Expected the Appendix K reference")
    require(sha256(source.replace(current, previous, 1)).hexdigest() == old[name], name)
    print("Historical hashes match 8 generators/helpers, 11 data files, 3 figures "
          "and the dependencies. Only the appendix letter changed in the recurrence checker.")


def exact_records(run):
    """Compare the original console values to the enclosed records as structured data."""
    for flag, suffix in (("", ""), (" --refine", "_refined")):
        doc = json.loads((DATA / f"bounds{suffix}.json").read_text())
        step = run.split(f"python3 replication/bounds.py{flag}\n")[1].splitlines()
        printed = [literal_eval(s) for s in step[:10]]
        require(printed == doc["first_hits"] +
                [doc["merger"], doc["sensitive"], doc["contact"]], "Affine and contact records")
        clock = run.split(f"python3 replication/clock.py{flag}\n")[1].split("\npython3 ")[0]
        require(json.loads(clock) == json.loads((DATA / f"clock{suffix}.json").read_text()),
                "Nonlinear clock record")
    print("Both rational grids match the archived transcript including all endpoint tests.")


def focused_records():
    table = json.loads((DATA / "bounds.json").read_text())
    cases = [v for v in table["first_hits"] if v["case"].startswith("negative-")]
    lines = (REF / "initial-decay.log").read_text().splitlines()
    for v, line in zip(cases, lines, strict=True):
        k = int(v["case"].split("-")[1])
        m = 1 / Fraction(v["eps"])
        prefix = f"k={k} m={m}   Gram identity   positive pivots "
        require(line.startswith(prefix), "Chain record")
        pivots = list(map(Fraction, line[len(prefix):].split()))
        require(len(pivots) == k and all(x > 0 for x in pivots), "Pivots")
    lines = (REF / "observations.log").read_text().splitlines()
    require(len(lines) == 10 and lines[-2].startswith("stored 6516 ") and
            lines[-1].startswith("finer  7613 "), "Refinement records")
    for row in lines[-2:]:
        values = map(float, row.split()[2:])
        accuracy = (6, 6, 6, 6, 5, 5)
        rounded = [round(x, n) for x, n in zip(values, accuracy, strict=True)]
        require(rounded == [.003768, .003765, .541409, .540895, 6.27116, 6.26955],
                "Late contact comparison")
    print("Four initial-decay records and the two late-contact meshes agree with the article.")
    print("This is a file and transcript comparison. No new numerical integration was run.")


if __name__ == "__main__":
    hashes, replay = archives()
    same_files(hashes)
    exact_records(replay)
    focused_records()
