#!/usr/bin/env python3
"""Rational checks of signed and complex first hits, merger signs and a contact.

All operations in the enclosures are integer or rational. The appendix
proves the differential residual and propagation bounds, excludes earlier
hits and proves uniqueness and nonreturn for the tuned merger parameter.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as F
import json
from math import isqrt, lcm
from pathlib import Path


def ensure(test, why):
    if not test:
        raise ArithmeticError(why)


def upper_div(n, d):
    return (n + d - 1) // d


@dataclass(frozen=True)
class Rule:
    digits: int
    degree: int
    mesh: int

    @property
    def scale(self):
        return 10**self.digits

    def refined(self):
        return Rule(self.digits+20, self.degree+16, self.mesh*5//4)


@dataclass(frozen=True)
class System:
    # M(x) = B + diag(c + x*l + x**2*q) in y' = M(x)y.
    kind: str
    m: int | F  # epsilon = 1/m
    B: tuple
    c: tuple
    linear: tuple
    quadratic: tuple
    left: int


def cycle(n, m):
    d = tuple(F(2*i*m, n-1) for i in range(n))
    b = tuple(tuple(m if j == i+1 else -1 if (i, j) == (n-1, 0) else 0
                    for j in range(n)) for i in range(n))
    return System(f"negative-{n}", m, b, tuple(v-m for v in d), d, (0,)*n, -2)


def rotation(n=18, m=40):
    # Skew coupling from the derivative of the orthogonal frame.
    b = tuple(tuple(i-j if abs(i-j) == 1 else 0 for j in range(n)) for i in range(n))
    return System(f"rotation-{n}", m, b, tuple(m*(i-1) for i in range(n)),
                  tuple(m*i for i in range(n)), (0,)*n, -2)


def pair(nu, m):
    # Remove the common rotation i, use Re u, Im u, Re v, Im v.
    b = ((0, -nu*m, 1, 0), (nu*m, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0))
    return System(f"complex-{nu}", m, b, (-m, -m, 0, 0), (0, 0, m, m), (0,)*4, -3)


def normalized(m, d, lead):
    b = ((0, -2, 1), (1, 0, -1), (-1, 1, 0))
    polys = ((-m, m*d, m), (-m, 0, m), (0, 0, 0))
    diagonal = tuple(tuple(x-v[lead] for x in v) for v in polys)
    return System("triple", m, b, *diagonal, -2)


def matrices(M, x, h):
    """Generate the sparse rational coefficients of h M(x+h*t).

    Also return a symmetric-part bound on 0<=t<=1, multiplied by D.
    Here the off-diagonal part is independent of t.
    """
    n = len(M.B)
    parts = [[h*v for v in row] for row in M.B]
    for i, (c, b, a) in enumerate(zip(M.c, M.linear, M.quadratic, strict=True)):
        parts[i][i] += h*(c+x*(b+x*a))
        parts[i] += [h*h*(b+2*x*a), h*h*h*a]
    D = 2*lcm(*(value.denominator for row in parts for value in row))
    H = [[int(D*v) for v in row] for row in parts]
    mu = max(row[i]+max(0, row[n])+max(0, row[n+1]) +
             sum(abs(row[j]+H[j][i])//2 for j in range(n) if j != i)
             for i, row in enumerate(H))
    rows = []
    for i, row in enumerate(H):
        entries = [(j, v) for j, v in enumerate(row[:n]) if v]
        if row[n]:
            entries.append((n+i, row[n]))
        if row[n+1]:
            entries.append((2*n+i, row[n+1]))
        rows.append(entries)
    return D, mu, rows


def step(M, x, h, center, error, rule):
    """Integer Taylor polynomial and an a posteriori Euclidean error bound."""
    D, mu, rows = matrices(M, x, h)
    n = len(rows)
    v = list(center) + [0]*(2*n)
    total = list(center)
    majorant = list(map(abs, center))
    N = rule.degree
    for j in range(1, N+1):
        den = D*j
        c = []
        for i, row in enumerate(rows):
            value = sum(a*v[k] for k, a in row)//den
            total[i] += value
            majorant[i] += abs(value)
            c.append(value)
        v = c+v[:2*n]
    # Degrees N, N+1, N+2 of D*h*M*P are computed exactly.
    rem = 0
    for _ in range(3):
        rem += max(abs(sum(a*v[k] for k, a in row)) for row in rows)
        v = [0]*n+v[:2*n]
    E = (isqrt(n-1)+1)*(N*(N+1)//2+upper_div(rem, D))
    ensure(mu < 32*D, "Exceptional step length")
    num, den = (32*D)**32, (32*D-mu)**32
    full = max(num, den)
    updated = upper_div(num*error+full*E, den)
    uniform = upper_div(full*(error+E), den)
    return total, updated, majorant, uniform


def march(M, x, stop, center, error, rule, test=False):
    count = 0
    h0 = F(1, rule.mesh)
    while x < stop:
        h = min(h0, stop-x)
        for _ in range(60):
            result, radius, values, uniform = step(M, x, h, center, error, rule)
            if not test or sum((u+uniform)**2 for u in values) < rule.scale**2:
                break
            h /= 2
        else:
            raise ArithmeticError(f"Unable to exclude earlier hit at {x}")
        center, error = result, radius
        x += h
        count += 1
    return center, error, count


def first_hit(M, lo, hi, sign, rule):
    c, e = [rule.scale]+[0]*(len(M.B)-1), 0
    a, p, r = F(M.left), F(lo), F(hi)
    c, e, n1 = march(M, a, F(-1), c, e, rule)
    c, e, n2 = march(M, F(-1), p, c, e, rule, test=True)
    ensure(sum((abs(v)+e)**2 for v in c) < rule.scale**2, "Lower bound failed")
    f, ef, values, uniform = step(M, p, r-p, c, e, rule)
    ensure(sum(max(0, abs(v)-ef)**2 for v in f) > rule.scale**2, "Upper bound failed")
    ensure(uniform*10**32 < rule.scale, "Insufficient precision in exit step")
    if sign:
        ensure(sign*c[-1] > values[-1]-abs(c[-1])+uniform, "Sign at first hit")
    return dict(case=M.kind, eps=str(1/F(M.m)), lower=lo, upper=hi, steps=n1+n2+1,
                time_lower=str((p-a)*M.m), time_upper=str((r-a)*M.m),
                last_sign=sign if sign else None, exit_step_error_below="1e-32")


def merger(m, lo, hi, rule):
    signs = []
    for endpoint in (lo, hi):
        d = F(endpoint)
        cuts = (-2, -1-d, -1+d, F(".64"))
        leads = (0, 1, 2)
        center, err, steps = [rule.scale, 0, 0], 0, 0
        for start, stop, lead in zip(cuts[:-1], cuts[1:], leads, strict=True):
            M = normalized(m, d, lead)
            center, err, count = march(M, F(start), stop, center, err, rule)
            steps += count
        value = center[leads[-1]]
        ensure(err*10**22 < rule.scale, "Merger precision")
        sign = 1 if value > 0 else -1
        ensure((abs(value)-err)*10**12 > rule.scale, "Sign margin")
        signs.append(dict(d=endpoint, sign=sign, steps=steps, error_below="1e-22",
                          lower_times_1e15=(value-err)*10**15//rule.scale,
                          upper_times_1e15=upper_div((value+err)*10**15, rule.scale)))
    ensure(signs[0]["sign"] == -signs[1]["sign"], "Missing sign change")
    ensure(0 < F(hi)-F(lo) <= F(1, 10**10), "Width needed for uniqueness")
    return dict(case="triple", eps=f"1/{m}", endpoint_checks=signs)


def sensitive_pair(rule):
    """Prove an interval of nonreturn for the analytic pair at one fixed epsilon."""
    eps = "0.0416416249505671324657747277204661272480"
    freq = "2.0778239982616605442733281086936524655384"
    m = 1/F(eps)
    ensure(24 < m < 25 and F(11, 4)**145 < 10**64, "Analytic comparison constants")
    samples = []
    for t, lower, upper in (
        ("-0.3060526353", 1, 2),
        ("-0.3060526352", 0, 1),
        ("0", 0, F(1, 1000)),
        ("0.3062431213", 0, 1),
        ("0.3062431214", 1, 2),
        ("1", 3, 4),
    ):
        M = pair(F(freq)+F(t)*F(1, 10**36), m)
        c, err, count = march(M, F(-3), F(4), [rule.scale, 0, 0, 0], 0, rule)
        lo = sum(max(0, abs(x)-err)**2 for x in c)
        hi = sum((abs(x)+err)**2 for x in c)
        ensure((lower*rule.scale)**2 < lo <= hi < (upper*rule.scale)**2, "Bad norm bracket")
        ensure(err*10**32 < rule.scale, "Unresolved terminal norm")
        samples.append(dict(t=t, steps=count, lower=str(lower), upper=str(upper),
                            norm_lower_times_1e15=isqrt(lo*10**30)//rule.scale,
                            norm_upper_times_1e15=1+isqrt(hi*10**30)//rule.scale))
    hit = first_hit(M, "3.9876602074", "3.9876602075", 0, rule)
    hit.update(case="t=1", eps=eps)
    return dict(epsilon=eps, nu0=freq, displacement="1e-36",
                sample_bounds=samples, hit=hit, error_below="1e-32")


def contact(refined):
    """Bound exp(-s**2)+20*integral(exp(-r**2),r=-10..s)."""
    degree = 426 if refined else 400

    def levels(s):
        a, b = F(1), F(1)
        partial = F(0)
        bounds = []
        for j in range(degree+2):
            partial += a+20*(s*a+10*b)/(2*j+1)
            if j >= degree:
                bounds.append(partial)
            a *= -s*s/(j+1)
            b *= F(-100, j+1)
        return bounds[1], bounds[0]

    small, big = "0.0282094791", "0.0282094800"
    lo, hi = "0.03772392214", "0.03772392215"
    ensure(F(small)*levels(F(4))[1] < 1, "No-hit comparison")
    ensure(F(big)*levels(100*F(lo))[1] < 1 < F(big)*levels(100*F(hi))[0],
           "Late bracket failed")
    return dict(epsilon="1/10000", small_d=small, large_d=big, terminal="0.04",
                lower=lo, upper=hi, even_degree=degree)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent / "data")
    parser.add_argument("--refine", action="store_true")
    args = parser.parse_args()
    first = Rule(220, 175, 128)
    if args.refine:
        first = first.refined()
    hits = []
    for item in (
        (cycle(3, 80), ".6519440312", ".6519440313", -1),
        (cycle(4, 80), ".6358731511", ".6358731512", -1),
        (cycle(5, 80), ".5988402016", ".5988402017", -1),
        (cycle(5, 64), ".5988904605", ".5988904606", 1),
        (pair(F(3, 2), 64), "2.6986730540", "2.6986730541", 0),
        (pair(F(9, 4), 64), "3.0272413391", "3.0272413392", 0),
        (rotation(), "-0.4253197182", "-0.4253197181", 1),
    ):
        result = first_hit(*item, first)
        print(result, flush=True)
        hits.append(result)
    change = merger(128, ".0932737814", ".0932737815", first)
    print(change, flush=True)
    interval = sensitive_pair(first)
    print(interval, flush=True)
    value = contact(args.refine)
    print(value, flush=True)
    data = dict(affine=vars(first), first_hits=hits,
                merger=change, contact=value, sensitive=interval)
    name = "bounds_refined.json" if args.refine else "bounds.json"
    args.out.mkdir(exist_ok=True, parents=True)
    (args.out / name).write_text(json.dumps(data, indent=2, sort_keys=True)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
