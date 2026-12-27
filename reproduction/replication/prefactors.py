#!/usr/bin/env python3
"""Independent frozen-graph quadratures for late exits and a nonlinear clock."""
from __future__ import annotations

import argparse
import csv
from math import erf, exp, log, pi, sqrt
from pathlib import Path

from scipy.integrate import quad, solve_ivp

from common import DATA, compare, require, write_rows


def graph_jet(x, b):
    """Equilibrium and derivatives of z=Z(x,u) along the nonzero branch."""
    m = 4*x/(1+sqrt(1+8*b*x))
    dm = 2/(1+2*b*m)
    rate = (m-1+sqrt((m+1)**2+8*b*m*m))/2
    v = 2*m/(1+rate)
    # Differentiate Z_u F = -Z+u^2 twice in u, then include eps Z_x.
    w2 = (2-2*v*(1+b*v))/(1+2*rate+b*m*v)
    dv = (2-v*(1+b*v))*dm/(1+rate+b*m*v)
    z1 = -(2*m-v)*dm/(1+b*m*v)
    dz1_du = (w2*dm-dv-b*(v+m*w2)*z1)/(1+rate+b*m*v)
    return m, dm, rate, v, w2, z1, dz1_du


def along_branch(x, b):
    m, dm, rate, v, w2, z1, dz1_du = graph_jet(x, b)
    f1 = b*m*z1
    # h_0=b(u Z_u-Z), g_0=-b Z for k=1+u. Evaluate a at m_*(x).
    a_h = b*w2/(1+b*v)
    a_g = -2*b/((1+rate)*(1+b*v))
    return b*(m*dz1_du-z1)+a_h*(dm-f1), -b*z1+a_g*(dm-f1)


def outgoing(t, b, delta, r0, tol):
    """Integrate on a frozen unstable orbit, using fast time for both primitives."""
    m, _, rate, v, w2, _, _ = graph_jet(t, b)

    def rhs(_, state):
        r, secant, tangent, _, _ = state
        growth = (m+r)*(1+b*secant)
        glin = r*(1+b*secant)+(m+r)*(1+b*tangent)
        dh = b*((m+r)*(tangent-v)+r*(v-secant))
        dg = -b*r*secant
        return [r*growth, 2*m+r-secant*(1+growth),
                2*(m+r)-tangent*(1+glin), dh, dg]

    def circle(_, state):
        r, secant = state[:2]
        return (m+r)**2+(m*m+secant*r)**2-delta**2

    circle.terminal = True
    initial = [r0, v+w2*r0/2, v+w2*r0,
               b*m*w2*r0/rate, -b*v*r0/rate]
    out = solve_ivp(rhs, (0., 500.), initial, method="DOP853",
                    rtol=tol, atol=tol*1e-3, events=circle)
    require(out.success and out.status == 1, "Missing outgoing hit")
    r, secant, tangent, uh, ug = out.y[:, -1]
    flux = (m+r)*r*(1+b*secant)
    require(abs((-(m*m+r*secant)+(m+r)**2)/flux-tangent) < 200*tol,
            "Tangent equation and secant equation disagree")
    return m+r, flux, uh, ug


def coefficients(r0, tol):
    t, b, delta = .06, .8, .25
    m_hit, flux, u_h, u_g = outgoing(t, b, delta, r0, tol)
    bh, bg = (quad(lambda x: along_branch(x, b)[j], 0., t,
                   epsabs=1e-13, epsrel=1e-13)[0] for j in range(2))
    return dict(m_hit=m_hit, h_boundary=u_h, h_branch=bh, g_boundary=u_g,
                g_branch=bg, B=flux/m_hit**2*exp(-u_h-bh), L_g=u_g+bg)


def vector_comparison(folder):
    result = coefficients(1e-9, 1e-12)
    ref = coefficients(1e-6, 2e-10)
    changes = compare(result, ref, result.keys())
    require(max(changes.values()) < 1e-8, "Frozen quadrature changed with cutoff")
    write_rows(folder, "contact_frozen", [{**result, **changes}])
    rows = []
    with (folder/"contact_vector.csv").open(encoding="utf-8") as stream:
        for raw in csv.DictReader(stream):
            a = {k: float(v) for k, v in raw.items() if v}
            w = 1/a["denominator"]
            e = a["epsilon"]
            J = sqrt(pi)/2*(1+erf(a["t"]/w))
            B = w*J*exp((a["branch_action"]-a["derivative_action"])/e)
            time = (a["clock_excess"]-a["clock_limit"])/e
            predicted = log(result["m_hit"]/(.25*a["d"]))+result["L_g"]
            rows.append(dict(denominator=int(1/w), B_predicted=result["B"], B_shooting=B,
                             B_error=B-result["B"], clock_excess=time,
                             clock_prediction=predicted, clock_error=time-predicted))
    require(abs(rows[-1]["B_error"]) < .001 and abs(rows[-1]["clock_error"]) < .003,
            "Late derivative or nonlinear clock mismatch")
    print("Vector late exit", rows[-1], flush=True)
    write_rows(folder, "contact_prefactor", rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=DATA)
    vector_comparison(parser.parse_args().out)
