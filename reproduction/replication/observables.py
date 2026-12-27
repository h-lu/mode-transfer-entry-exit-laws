#!/usr/bin/env python3
"""Read the plotted merger ratios and compare a separate fine late-hit solve.

The optional --refine performs one floating-point comparison at w = 1/1600.
There is no integration in the default mode. No stored table is overwritten.
"""
import argparse
import csv
from math import erf, exp, expm1, isclose, log, pi, sqrt

from common import DATA, require


def rows(name):
    with (DATA / (name + ".csv")).open(encoding="utf-8") as stream:
        return [{k: float(v) for k, v in row.items() if v} for row in csv.DictReader(stream)]


def paths():
    q0 = -log(2*sqrt(pi))
    for row in rows("merging_zeros"):
        h, d, q = row["h"], row["d"], row["q"]
        z = d/h
        require(isclose(z*z, q-log(h), rel_tol=2e-15), "wrong meeting coordinate")
        target = -h/(2*z)
        ratio = (q-q0)/target
        require(isclose(row["predicted_shift"], target, rel_tol=2e-15), "shift denominator")
        require(isclose(row["shift_ratio"], ratio, rel_tol=3e-14), "figure ordinate")
        print(f"eps={h*h:.0e}  z={z:.12f}  (q-q0)/(-h/(2z))={ratio:.12f}")


def numbers(row, frozen):
    w = 1/row["denominator"]
    e = w*w
    J = sqrt(pi)*(1+erf(row["t"]/w))/2
    B = w*J*exp((row["branch_action"]-row["derivative_action"])/e)
    time = (row["clock_excess"]-row["clock_limit"])/e
    guess = log(frozen["m_hit"]/(.25*row["d"]))+frozen["L_g"]
    return (row["branch_action"], row["derivative_action"], B, frozen["B"], time, guess)


def late(refine):
    row = rows("contact_vector")[-1]
    frozen = rows("contact_frozen")[0]
    require(row["denominator"] == 1600, "missing final mesh")
    saved = numbers(row, frozen)
    pref = rows("contact_prefactor")[-1]
    for k, value in zip(("B_shooting", "B_predicted", "clock_excess", "clock_prediction"),
                        saved[2:], strict=True):
        require(isclose(value, pref[k], rel_tol=2e-14), "incorrect log or clock conversion")
    e = row["epsilon"]
    # The analytic branch data are held fixed in this two-mesh comparison.
    change = saved[2]*expm1(row["derivative_action_diff"]/e)
    dt = row["clock_excess_diff"]/e
    print("I/eps %.10f   decimal exponent %.10f" % (saved[0]/e, -saved[0]/(e*log(10))))
    print(f"Two-mesh differences bounded numerically by {change:.6g} (scaled B), {dt:.6g} (clock)")
    print("I, derivative action, scaled B, frozen B, excess clock, clock prediction")
    print("stored", int(row["nodes"]), *(f"{x:.13g}" for x in saved))
    if refine:
        from contacts import vector
        from prefactors import coefficients
        extra = vector(1600, 1e-8, 240)
        ref = coefficients(1e-10, 2e-13)
        fine = numbers(extra, ref)
        print("finer ", extra["nodes"], *(f"{x:.13g}" for x in fine))
        for x, y, decimals in zip(saved, fine, (6,6,6,6,5,5), strict=True):
            require(round(x, decimals) == round(y, decimals), "reported decimal comparison")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", action="store_true")
    args = parser.parse_args()
    paths()
    late(args.refine)
