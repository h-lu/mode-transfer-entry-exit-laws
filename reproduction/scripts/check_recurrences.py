"""Compare short exact Taylor steps with direct rational polynomial arithmetic.

These local tests use different implementations of the coefficient rules.
The full trajectory enclosures are run by the two replication programs.
"""
from fractions import Fraction as F
from math import ceil, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "replication"))
import bounds
import clock


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def affine(model, x, h, N=14, seed=5):
    """Straight dense products for the affine diagonal systems of Appendix K."""
    m = len(model.B)
    rule = bounds.Rule(26, N, 1)
    c = [(-1)**i * rule.scale // (i+3) for i in range(m)]
    old, new, maj, tube = bounds.step(model, x, h, c, seed, rule)
    check(all(a == 0 for a in model.quadratic), "Expected affine diagonal")
    a = [[h*model.B[i][j] for j in range(m)] for i in range(m)]
    b = [h*h*v for v in model.linear]
    for i in range(m):
        a[i][i] += h*(model.c[i]+x*model.linear[i])
    # Constant, then linear coefficient of each product, as rationals.
    p = [c]

    def product(j):
        return [sum(a[i][k]*p[j][k] for k in range(m)) +
                (b[i]*p[j-1][i] if j else 0) for i in range(m)]

    for j in range(N):
        p.append([v//(j+1) for v in product(j)])
    check(old == list(map(sum, zip(*p))), "Affine center")
    check(maj == [sum(map(abs, row)) for row in zip(*p)], "Coefficient envelope")
    rem = max(map(abs, product(N))) + max(abs(l*v) for l, v in zip(b, p[N]))
    E = (isqrt(m-1)+1)*(N*(N+1)//2+ceil(rem))
    mu = max(a[i][i]+max(0, b[i]) +
             sum(abs(a[i][j]+a[j][i]) for j in range(m) if i != j)/2
             for i in range(m))
    exp_bound = (1-mu/32)**-32
    major = max(1, exp_bound)
    check(new == ceil(exp_bound*seed+major*E) and tube == ceil(major*(seed+E)),
          "Affine endpoint and step radii")


def nonlinear():
    """Unscaled Fraction coefficients, cubic computed by a triple sum."""
    N, m, D = 12, 40, 10**30
    x, h = F(13, 25), F(1, 234)
    c = [D//9, -D//13, D//17, D//31, D//7]
    fast = [F(-1), x, 2*x+1]
    out = clock.polynomial(c, x, h, N, D)
    y = [[F(v, D)] for v in c]
    for j in range(N):
        sq = sum(y[i][a]*y[i][j-a] for i in range(3) for a in range(j+1))
        vals = []
        for i in range(3):
            drift = m*(fast[i]*y[i][j]+(i*h*y[i][j-1] if j else 0))
            rotate = (y[i-1][j] if i else 0) - (y[i+1][j] if i < 2 else 0)
            product = sum(y[3][a]*y[i][j-a] for a in range(j+1))
            cubic = sum(y[l][a]*y[l][b]*y[i][j-a-b] for l in range(3)
                        for a in range(j+1) for b in range(j-a+1))
            vals.append(drift+rotate+product-m*cubic)
        vals.extend((m*sq, y[3][j]+m*sq))
        for pol, v in zip(y, vals, strict=True):
            pol.append(F((D*h*v)//(j+1), D))
    check(all(value == D*f for vec, pol in zip(out, y, strict=True)
              for value, f in zip(vec, pol, strict=True)), "Nonlinear coefficient mismatch")


def main():
    models = [bounds.cycle(5, 80), bounds.pair(F("2.0778239982616605442733281086936524655384"),
                                              1/F("0.0416416249505671324657747277204661272480")),
              bounds.rotation()]
    models += [bounds.normalized(128, F(".0932737814"), j) for j in range(3)]
    for model in models:
        for x in (F(-13, 7), F(10, 19)):
            affine(model, x, F(1, 221))
    nonlinear()
    print("Exact short-step checks passed for 12 linear tests and the vector cubic recurrence.")


if __name__ == "__main__":
    main()
