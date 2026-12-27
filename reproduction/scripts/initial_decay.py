#!/usr/bin/env python3
"""Check the quadratic identity for every negative chain in the first-hit table.

The March algorithm propagates error to -1 without testing the norm there.
This checks the separate precondition for ruling out hits before -1. It never
calls a time step. Each worker uses rational arithmetic on one matrix pair.
"""
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "replication"))
from bounds import cycle


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def check(case):
    k, m = case
    s = cycle(k, m)
    require(s.left == -2 and all(q == 0 for q in s.quadratic), "support")
    require(s.linear == tuple(Q(2*m*i, k-1) for i in range(k)), "slopes")
    require(all(u >= 0 for u in s.linear), "monotonicity on [-2,-1]")
    # Matrix of -2 y^T A(-1) y from the actual x-generator M=mA.
    h = [[-Q(s.B[i][j]+s.B[j][i]+(2*(s.c[i]-s.linear[i]) if i == j else 0), m)
          for j in range(k)] for i in range(k)]
    gram = [[Q() for _ in range(k)] for _ in range(k)]

    def square(weight, vector):
        for i, x in vector.items():
            for j, y in vector.items():
                gram[i][j] += weight*x*y

    for j in range(k-1):
        square(1, {j: 1, j+1: -1})
    for j in (0, k-1):
        square(1-Q(1, m), {j: 1})
    square(Q(1, m), {0: 1, k-1: 1})
    require(h == gram, "endpoint coefficients")
    # Independent positivity test by rational Schur complements.
    pivots = []
    while h:
        d = h[0][0]
        require(d > 0, "strict decay")
        pivots.append(str(d))
        h = [[h[i][j] - h[i][0]*h[0][j]/d for j in range(1, len(h))]
             for i in range(1, len(h))]
    return f"k={k} m={m}   Gram identity   positive pivots " + " ".join(pivots)


def table(filename):
    doc = json.loads((ROOT / "replication/data" / filename).read_text())
    return [(int(item["case"].split("-")[1]), 1/Q(item["eps"]))
            for item in doc["first_hits"] if item["case"].startswith("negative-")]


def main():
    cases = [(3,80), (4,80), (5,80), (5,64)]
    require(table("bounds.json") == cases == table("bounds_refined.json"), "coverage")
    with ProcessPoolExecutor(max_workers=len(cases), mp_context=get_context("spawn")) as pool:
        for result in pool.map(check, cases):
            print(result)


if __name__ == "__main__":
    main()
