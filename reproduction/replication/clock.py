#!/usr/bin/env python3
"""Integer polynomial defect bounds for a rotating nonlinear passage.

The state is (Y1,Y2,Y3,W,J) with Y=R^T y, W=z/eps and
J=T-(1+1/eps)(x-a). All tests use integers or exact rational numbers.
The proof of the propagation bound and first-hit test is in the appendix on finite enclosures.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as F
from math import ceil, lcm
from pathlib import Path

N_INV = 40
START = -2
CONE = "0.55"
X_BRACKET = ("0.64703097837", "0.64703097838")
T_BRACKET = ("108.652428711", "108.652428713")
W_BRACKET = ("0.04419578951", "0.04419578958")
TUBE = F(1, 10**8)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def polynomial(center, x, h, degree, scale):
    """Compute floor-rounded degree-N coefficients at x, with t=(x_new-x)/h."""
    n, D = N_INV, scale
    D2 = D*D
    unit = lcm(x.denominator, h.denominator)
    diag = (-n*unit, n*int(x*unit), n*int((2*x+1)*unit))
    shift = n*int(h*unit)
    numerator, denom = h.numerator, h.denominator
    denom_fast = unit*D2*denom
    u, v, w, slow, clock = ([z] for z in center)
    weight = []
    for j in range(degree):
        # Coefficients of |Y|^2 and W-n|Y|^2 scaled by D^2.
        sq = sum(u[i]*u[j-i]+v[i]*v[j-i]+w[i]*w[j-i] for i in range(j+1))
        weight.append(D*slow[j]-n*sq)
        # D times the linear part of the vector field, times 'unit'.
        linear = (diag[0]*u[j]-unit*v[j],
                  diag[1]*v[j]+unit*(u[j]-w[j])+(shift*v[j-1] if j else 0),
                  diag[2]*w[j]+unit*v[j]+(2*shift*w[j-1] if j else 0))
        for y, a in zip((u, v, w), linear, strict=True):
            product = sum(weight[i]*y[j-i] for i in range(j+1))
            y.append(numerator*(D2*a+unit*product)//((j+1)*denom_fast))
        slow.append(numerator*n*sq//((j+1)*denom*D))
        clock.append(numerator*(D*slow[j]+n*sq)//((j+1)*denom*D))
    return u, v, w, slow, clock


def bound(p, radius):
    """Upper bound for a polynomial with integer coefficients on |t|<=radius."""
    result = 0
    for coefficient in reversed(p):
        result = result*radius + abs(coefficient)
    return result


def step(center, error, x, h, degree, D, radius):
    n = N_INV
    P = polynomial(center, x, h, degree, D)
    fast, slow = P[:3], P[3]
    majorant_y = F(max(bound(p, radius) for p in fast), D)
    majorant_w = F(bound(slow, radius), D)
    d = max(F(1), abs(x), abs(2*x+1)) + 2*h*radius
    square = 3*n*majorant_y**2
    field = max((n*d+2+majorant_w+square)*majorant_y, majorant_w+square)
    # A bound on D times the complete differential defect on [0,1].
    residual = degree*(degree+1)//2 + ceil(D*h*field/radius**degree)
    y_bounds = [bound(p, 1) for p in fast]
    y0 = F(max(y_bounds), D)+TUBE
    w0 = F(bound(slow, 1), D)+TUBE
    # Upper bound on the diagonal plus off-diagonal absolute row sum.
    top = max(-1, 2*(x+h)+1)
    rate = ceil(max(n*top+2+w0+4*n*y0**2+y0, 1+6*n*y0))
    require(h*rate < 8, "Growth bound unavailable")
    growth = (1-h*rate/8)**(-8)
    updated = ceil((error+residual)*growth)
    require(updated < D*TUBE, f"Error left comparison tube at {x}")
    inside_bound = sum((v+updated)**2 for v in y_bounds)
    return [sum(p) for p in P], updated, inside_bound


def certify(mesh=200, degree=100, digits=90, radius=5):
    D = 10**digits
    size = (D//4)**2
    center, error = [D//4, 0, 0, 0, 0], 0
    x, count = F(START), 0
    x0, low, high = map(F, [CONE, *X_BRACKET])
    require(START < -1 < x0 < low < high, "Section ordering")
    for endpoint in (F(-1), x0, low, high):
        while x < endpoint:
            h = min(F(1, mesh), endpoint-x)
            center, error, upper = step(center, error, x, h, degree, D, radius)
            if -1 <= x < x0:
                require(upper < size, f"Interior size test at {x}")
            count += 1
            x += h
        if endpoint == x0:
            u, v, w = center[:3]
            require(w > error and (abs(u)+error)**2 + (abs(v)+error)**2 < (w-error)**2,
                    "Direction cone at x0")
        if endpoint in (low, high):
            T = (N_INV+1)*(x-START)+F(center[-1], D)
            W = F(center[-2], D)
            if endpoint == low:
                require(sum((abs(i)+error)**2 for i in center[:3]) < size, "Lower radius")
                require(T-error*F(1, D) > F(T_BRACKET[0]), "Lower time")
                require(W-error*F(1, D) > F(W_BRACKET[0]), "Lower slow coordinate")
            else:
                require(sum(max(0, abs(i)-error)**2 for i in center[:3]) > size, "Upper radius")
                require(T+error*F(1, D) < F(T_BRACKET[1]), "Upper time")
                require(W+error*F(1, D) < F(W_BRACKET[1]), "Upper slow coordinate")
    require(error*10**18 < D, "End error threshold")
    return dict(eps="1/40", delta="1/4", mesh=f"1/{mesh}", degree=degree, digits=digits,
                majorant_radius=radius, steps=count, x0=CONE, x=X_BRACKET,
                time=T_BRACKET, z_over_eps=W_BRACKET, final_component_error_below="1e-18")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent / "data")
    parser.add_argument("--refine", action="store_true")
    args = parser.parse_args()
    if args.refine:
        row = certify(250, 110, 105, 6)
        filename = "clock_refined.json"
    else:
        row = certify()
        filename = "clock.json"
    args.out.mkdir(exist_ok=True, parents=True)
    text = json.dumps(row, sort_keys=True, indent=2)+"\n"
    (args.out/filename).write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
