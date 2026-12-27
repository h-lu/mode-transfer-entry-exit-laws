#!/usr/bin/env python3
"""Signed chain experiments. Floating point comparisons, not enclosures."""
from __future__ import annotations

import argparse
from math import cos, exp, pi, prod, sin
from pathlib import Path

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

from common import DATA, require, write_rows

TIGHT = (2e-12, 8e-14)
LOOSE = (6e-10, 3e-12)


def integral(f, a, b):
    return quad(f, a, b, epsabs=2e-12, epsrel=2e-12, limit=180)[0]


def positive_action(slopes):
    """Evaluate the action integral using y=x^k at zero, y=1/x at infinity."""
    k = len(slopes)
    left = slopes[1:]-slopes[0]
    right = slopes[-1]-slopes[:-1]

    def half(gaps):
        return (integral(lambda x: k*x**(k-3)*prod(x**k+g for g in gaps)**(-2/k), 0, 1)
                + integral(lambda x: prod(1+x*g for g in gaps)**(-2/k), 0, 1))

    amplitude = prod((p/m)**(j/k-.5)
                     for j, (p, m) in enumerate(zip(right, left, strict=True), 1))
    return (half(left)+half(right))/2, amplitude


def right_tail(slopes, end):
    """Remove the two infinite-tail corrections from the negative-corner law.

    Put w=1/t, l=t*d[-1]-u*w**(k-1). The scalar u is real and
    bounded on t>=end. The first integrand is (l-q)/w**2.
    Normalize the leading eigenvector at its last entry for the
    second integrand, the logarithmic derivative of the transport
    projection divided by w**2. See the replication notes.
    """
    k = len(slopes)
    gaps = slopes[-1]-slopes[:-1]

    def root(w):
        def f(u):
            return u*prod(g-u*w**k for g in gaps)-1
        return brentq(f, 0., 1.7/prod(gaps), xtol=1e-15, rtol=2e-15)

    def transport(w):
        u = root(w)
        p = u*w**k
        weights = np.r_[-p/(gaps-p), 1.]
        weights /= weights.sum()
        rate_prime = slopes @ weights
        return np.cumsum(weights[:-1]) @ ((rate_prime-slopes[:-1])/(gaps-p)) / w

    return np.array([integral(lambda w: -root(w)*w**(k-3), 0, 1/end),
                     integral(transport, 0, 1/end)])


def eigenvalue_check(slopes, end):
    """Directly integrate the two actions, splitting at each simple turn."""
    k = len(slopes)
    cyclic = np.eye(k, k=1)
    cyclic[-1, 0] = -1.

    def half(d):
        # The unique derivative zero in the highest gap.
        def deriv(x):
            return sum(prod(x-z for j, z in enumerate(d) if j != i) for i in range(k))

        at = brentq(deriv, d[-2], d[-1])
        turn = (-prod(at-z for z in d))**(-1/k)
        require(end > turn, "Cut does not contain both turns")

        def spectral(t):
            a = np.linalg.eigvals(np.diag(t*(d-d[-1]))+cyclic)
            return max(a, key=lambda x: (x.real, x.imag))

        # The reflected half has slopes -d[::-1] by transposition.
        re = integral(lambda t: spectral(t).real, 0, turn)
        re += integral(lambda t: spectral(t).real, turn, end)
        im = integral(lambda t: abs(spectral(t).imag), 0, turn)
        return np.array([re, im])

    return half(slopes)+half(-slopes[::-1])


def log_passage(slopes, left, right, eta, corner, tol):
    """Integrate the coupled direction and log norm, normalized by max_i t*d_i."""
    def rhs(t, y):
        z = y[:-1]
        f = t*slopes*z
        f[:-1] += z[1:]
        f[-1] += corner*z[0]
        rate = z @ f/(z @ z)
        result = np.empty_like(y)
        result[:-1] = f-rate*z
        result[-1] = rate-max(slopes[0]*t, slopes[-1]*t)
        return result/eta

    v = np.zeros(len(slopes)+1)
    v[0] = 1.
    for start, finish in ((-left, 0.), (0., right)):
        sol = solve_ivp(rhs, (start, finish), v, method="DOP853", rtol=tol[0], atol=tol[1])
        require(sol.success, sol.message)
        v = sol.y[:, -1]
    length = np.linalg.norm(v[:-1])
    require(abs(length-1) < 1e-6, "Direction normalization drift")
    return v[-2]/length, v[-1]


def signed_data(folder):
    action_rows, phase_rows = [], []
    models = {str(k): np.linspace(0., 2., k) for k in range(3, 7)}
    models["asymmetric"] = np.array([0., .31, 1.09, 1.57, 2.])
    for name, slopes in models.items():
        k, cut = len(slopes), 4.
        action, prefactor = positive_action(slopes)
        left = right_tail(-slopes[::-1], cut)
        right = right_tail(slopes, cut)
        growth = action*cos(2*pi/k) - left[0] - right[0]
        theta = action*sin(2*pi/k)
        beta = pi*(1-1/k)
        finite = prefactor*exp(-left[1]-right[1])
        check = eigenvalue_check(slopes, cut)
        require(max(abs(check-[growth, theta])) < 4e-10, "Rotated action mismatch")
        action_rows.append(dict(case=name, k=k, cut=cut, positive=action, infinite_prefactor=prefactor,
                                real_finite=growth, imaginary=theta, finite_prefactor=finite,
                                eigen_real=check[0], eigen_imag=check[1], shift=beta))

        def observed(tau, tol):
            last, log_norm = log_passage(slopes, cut, cut, 1./tau, -1., tol)
            return last*exp(log_norm-tau*growth)/(2*finite)

        times = [8., 12., 16., 24., 32., 48., 64., 80.]
        if name == "4":
            times = sorted(set(times + list(np.arange(6., 26.001, .125))))
        for tau in times:
            actual = observed(tau, TIGHT)
            repeat = observed(tau, LOOSE)
            target = cos(theta*tau+beta)
            phase_rows.append(dict(case=name, k=k, inverse_eta=tau, actual=actual, prediction=target,
                                   unshifted=cos(theta*tau), abs_error=abs(actual-target),
                                   error_over_eta=(actual-target)*tau, tol_diff=abs(actual-repeat)))
    write_rows(folder, "signed_actions", action_rows)
    write_rows(folder, "signed_oscillations", phase_rows)
    print("signed transfer: rows, max |error|/eta, max tolerance difference",
          len(phase_rows), max(abs(r["error_over_eta"]) for r in phase_rows),
          max(r["tol_diff"] for r in phase_rows), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=DATA)
    signed_data(parser.parse_args().out)
