#!/usr/bin/env python3
"""Shoot to a prescribed late contact and evaluate the sensitivity and clock."""
from __future__ import annotations

import argparse
from math import exp, log, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.integrate import quad, solve_bvp
from scipy.special import erfc, erfcx

from common import DATA, compare, require, write_rows


def vector(den, tol, mesh, profiles=None):
    """Use log amplitude and normalized sensitivity to follow the unstable branch."""
    w = 1/den
    e = w*w
    delta, b = .25, .8
    a, t = -.15, .06
    l, r = a/w, t/w
    # u=w*f, z=w**2*g. L=log f, Q=log(dL/dlog d), R=(dg/dlog d)/exp Q.
    def ode(s, y):
        L, g, Q, R = y
        f = np.exp(L)
        dQ = f+b*w*R
        return np.array([-2*s+f+b*w*g, (-g+f*f)/w, dQ, (-R+2*f*f)/w-R*dQ])

    def boundary(y0, y1):
        u, z = w*np.exp(y1[0]), w*w*y1[1]
        return np.array([y0[1], y0[2], y0[3], (u*u+z*z)/delta**2-1])

    s = np.unique(np.r_[np.linspace(l, r, mesh+int(r-l)*4),
                        r-np.geomspace(.01*w, min(2., r/2), mesh)])
    # Exact scalar terminal solution for b=0, split to avoid overflow.
    L0 = np.empty_like(s)
    left = s <= 0
    c = sqrt(pi)/2
    L0[left] = -s[left]**2-np.log(w*exp(-r*r)/delta+c*(erfc(s[left])-erfc(r)))
    zeta = s[~left]
    L0[~left] = -np.log(c*erfcx(zeta)+(w/delta-c*erfcx(r))*np.exp(zeta**2-r*r))
    f0 = np.exp(L0)
    guess = np.array([L0, f0*f0, L0+s*s-L0[0]-l*l, 2*f0*f0/(1+4*w*f0)])
    sol = solve_bvp(ode, boundary, s, guess, tol=tol, max_nodes=60000)
    require(sol.success, f"Collocation failed at w=1/{den}: {sol.message}")
    u, z = w*np.exp(sol.y[0]), w*w*sol.y[1]
    norm = np.hypot(u, z)
    require(abs(norm[-1]-delta) < 1e-9 and np.max(norm[:-1]) < delta, "Unexpected tube crossing")
    d = exp(sol.y[0, 0]+l*l)*w/delta
    L, g, Q, R = sol.y[:, -1]
    u, z = u[-1], z[-1]
    velocity = (u*(-2*t*u+u*u+b*u*z)+z*(-z+u*u))/e
    varied = u*u+z*w*w*R
    require(velocity > 0 and varied > 0, "Inconsistent shooting derivatives")
    action = e*(Q+log(varied/velocity))
    # Three-point Gauss quadrature per collocation interval.
    dx = np.diff(sol.x)
    mid = (sol.x[1:]+sol.x[:-1])/2
    clock = 0.
    for xi, weight in [(-sqrt(.6), 5/9), (0., 8/9), (sqrt(.6), 5/9)]:
        clock += weight * np.dot(dx/2, np.exp(sol.sol(mid+xi*dx/2)[0])) * e

    def star(x):
        return 4*x/(1+sqrt(1+8*b*x))

    def rate(x):
        m = star(x)
        return (m-1+sqrt((m+1)**2+8*b*m*m))/2

    predicted = quad(rate, 0, t, epsabs=1e-14)[0]
    clock_star = quad(star, 0, t, epsabs=1e-14)[0]
    if profiles is not None:
        xplot = np.unique(np.r_[np.linspace(-.02, t, 601),
                                t-e*np.geomspace(.001, 80, 191)])
        Lx, gx = sol.sol(xplot/w)[:2]
        profiles.extend(dict(denominator=den, x=point, u=w*exp(amp), z=e*aux,
                             u_star=star(point) if point > 0 else 0.)
                        for point, amp, aux in zip(xplot, Lx, gx, strict=True))
    return dict(denominator=den, nodes=len(sol.x), epsilon=e, t=t, d=d,
                mass_ratio=d*delta*sqrt(pi)/w, u_hit=u, z_hit=z,
                derivative_action=action, branch_action=predicted, linear_action=t*t,
                clock_excess=clock, clock_limit=clock_star)


def main(folder):
    rows, profiles = [], []
    for den in (40, 100, 160, 250, 400, 640, 1000, 1600):
        image = den in (40, 160)
        coarse = []
        a = vector(den, 2e-8, 180, profiles if image else None)
        b = vector(den, 3e-7, 128, coarse if image else None)
        a["profile_diff"] = ""
        if image:
            differences = [abs(r[k]-s[k]) for r, s in zip(profiles[-len(coarse):], coarse, strict=True)
                           for k in ("u", "z")]
            a["profile_diff"] = max(differences)
            require(a["profile_diff"] < 1e-7, "Unstable plotted profile")
        a.update(compare(a, b, ("d", "u_hit", "derivative_action", "clock_excess")))
        require(a["derivative_action_diff"] < 1e-8, "Sensitivity changes with mesh")
        print("vector", den, a["mass_ratio"], a["derivative_action"], a["branch_action"],
              a["clock_excess"], a["clock_limit"], flush=True)
        rows.append(a)
    write_rows(folder, "contact_vector", rows)
    write_rows(folder, "contact_profiles", profiles)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=DATA)
    main(parser.parse_args().out)
