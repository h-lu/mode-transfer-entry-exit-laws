#!/usr/bin/env python3
"""Full three-mode solution and variational derivative at the merger zero."""
from __future__ import annotations

import argparse
from math import log, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp

from common import DATA, require, write_rows

B = np.array([[0., -2., 1.], [1., 0., -1.], [-1., 1., 0.]])
TIGHT = ("Radau", 3e-11, 2e-12)
REPEAT = ("BDF", 2e-11, 1e-13)


def generator(h, z, dz, lead):
    """After division by exp(S_d/eps), in scaled position (x+1)/h.

    When dz is present, the second block carries the partial derivative
    with respect to q at fixed position. The coefficients are continuous
    across the moving cuts, so the two boundary terms cancel there.
    """
    slopes = np.array([-1., 0., 1.])
    middle = np.array([0., 1., 0.])
    a = h*B + z*np.diag(middle-middle[lead])
    b = np.diag(slopes-slopes[lead])
    if dz:
        dq = dz*np.diag(middle-middle[lead])
        a = np.block([[a, np.zeros_like(a)], [dq, a]])
        b = np.kron(np.eye(2), b)
    return a, b


def transfer(eps, z, dz=0., method=TIGHT):
    """Return D/eps and optionally its q derivative for a given z."""
    h = sqrt(eps)
    a, b = -1/h, 1.64/h
    require(0 < z < min(-a/2, b), "Use a positive separation inside the cuts")
    y = np.zeros(6 if dz else 3)
    y[0] = 1/eps
    for left, right, lead in ((a, a/2, 0), (a/2, -z, 0), (-z, z, 1), (z, b, 2)):
        c0, c1 = generator(h, z, dz, lead)
        # Center the short initial transient at a local time origin.
        origin = 0. if left == a/2 else left

        def jac(t, _):
            return c0 + (t+origin)*c1

        sol = solve_ivp(lambda s, u: jac(s, u)@u, (left-origin, right-origin), y,
                        method=method[0], jac=jac, rtol=method[1], atol=method[2])
        require(sol.success, f"eps={eps}, t={sol.t[-1]+origin}, {method}: {sol.message}")
        y = sol.y[:, -1]
    return y[2], y[5] if dz else 0.


def thresholds(folder):
    """Locate each zero and evaluate a second propagator at the result."""
    data = []
    q0 = -log(2*sqrt(pi))
    for power in (4, 6, 8, 10, 12):
        eps = 10.**(-power)
        h = sqrt(eps)
        z0 = sqrt(log(1/eps)/2 + q0)
        q = q0 - h/(2*z0)
        for iteration in range(7):
            z = sqrt(log(1/eps)/2 + q)
            value, slope = transfer(eps, z, 1/(2*z))
            if abs(value) < 2e-11:
                break
            q -= value/slope
        require(abs(value) < 2e-11 and abs(slope) > 1., "Unresolved numerical root")
        target = -h/(2*z)
        check = transfer(eps, z, method=REPEAT)[0]
        require(abs(check/slope) < 0.01*abs(target), "Integrator comparison failed")
        row = dict(exponent=power, eps=eps, h=h, z=z, d=z*h, q=q, q_limit=q0,
                   predicted_shift=target, shift=q-q0, shift_ratio=(q-q0)/target,
                   slope=slope, residual=value, repeated_residual=check, newton_steps=iteration+1)
        print("triple", power, row["shift_ratio"], slope, check, flush=True)
        data.append(row)
    write_rows(folder, "merging_zeros", data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=DATA)
    thresholds(parser.parse_args().out)
