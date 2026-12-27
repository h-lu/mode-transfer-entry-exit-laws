#!/usr/bin/env python3
"""Plot the analytical curves and numerical comparisons in the article."""
from __future__ import annotations

import argparse
import csv
from math import pi
from scipy.special import erf, erfinv
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parent
os.environ.setdefault("MPLCONFIGDIR", str(ROOT.parent / "build" / "mplconfig"))
os.environ.setdefault("SOURCE_DATE_EPOCH", "1798243200")

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def rows(name):
    with (ROOT / "data" / f"{name}.csv").open(encoding="utf-8") as stream:
        return list(csv.DictReader(stream))


def style():
    mpl.rcParams.update({
        "font.family": "serif", "font.serif": ["DejaVu Serif"],
        "mathtext.fontset": "stix", "pdf.fonttype": 42, "font.size": 9.4,
        "axes.linewidth": 0.55, "axes.spines.right": False, "axes.spines.top": False,
        "xtick.major.width": 0.5, "ytick.major.width": 0.5,
        "xtick.major.size": 3, "ytick.major.size": 3,
        "legend.fontsize": 8.8, "axes.labelsize": 10.5,
    })


BLUE, RUST, DARK = "#075f88", "#b54a16", "#30323a"
FAINT, MIST, FILL = "#7d8389", "#ced1d4", "#f5dfcc"


def canvas(wide=1., gap=.29):
    fig, pair = plt.subplots(1, 2, figsize=(5.64, 2.21), width_ratios=[1, wide])
    fig.subplots_adjust(left=.084, bottom=.227, top=.824, right=.984, wspace=gap)
    for ax in pair:
        ax.tick_params(which="both", labelsize=8.7, colors=DARK, pad=3)
        ax.yaxis.set_major_formatter(mpl.ticker.StrMethodFormatter("{x:g}"))
        ax.set_axisbelow(True)
        ax.spines["left"].set_color(DARK)
        ax.spines["bottom"].set_color(DARK)
    return fig, pair


def title(ax, name):
    ax.set_title(name, fontsize=9.55, color=DARK, pad=6)


def save(fig, fname, title, folder):
    folder.mkdir(exist_ok=True, parents=True)
    fig.savefig(folder / f"{fname}.pdf", metadata={"Title": title, "Creator": "Matplotlib"})
    plt.close(fig)


def oscillation(folder):
    fig, (left, right) = canvas(1.25, .224)
    title(left, "(a) Two turning points")
    x = np.unique(np.r_[np.linspace(-3, 3, 3001), -1.5, 1.5])
    # With equal slopes and omega=-1, (l-t)^2 is the upper quadratic root.
    root = np.sqrt((5/9)*x*x+np.sqrt((16/81)*x**4-1+0j))
    diff = root.real-abs(x)
    for t in (-1.5, 1.5):
        left.axvline(t, color=FAINT, lw=.67, dashes=(1.4, 2.4))
    left.axhline(0, color=FAINT, lw=.55)
    left.plot(x, root.imag, color=RUST, lw=1.45, dashes=(3.8, 1.7))
    left.plot(x, diff, color=BLUE, lw=1.44)
    left.text(-2.70, .556, r"$\mathrm{Im}\,l$", fontsize=10, color=RUST)
    left.text(2.93, .586, r"$\mathrm{Re}\,l-q$", ha="right", fontsize=9.7, color=BLUE,
              bbox=dict(boxstyle="square,pad=.11", edgecolor="none", facecolor="white"))
    left.annotate("", xy=(2.17, -.072), xytext=(2.36, .522),
                  arrowprops=dict(arrowstyle="->", mutation_scale=7, lw=.65, color=BLUE))
    left.set(xlim=(-3, 3), xticks=[-3, -1.5, 0, 1.5, 3], xlabel=r"Scaled position $t$",
             ylim=(-.45, .84), yticks=[-.4, 0, .4, .8])
    title(right, "(b) Signed transmission")
    obs = [v for v in rows("signed_oscillations")
           if v["case"] == "4" and 8 <= float(v["inverse_eta"]) <= 20]
    param = next(row for row in rows("signed_actions") if row["case"] == "4")
    angle, psi = float(param["imaginary"]), float(param["shift"])
    z = np.linspace(8, 20, 1300)
    right.axhline(0, color=FAINT, lw=.55)
    right.plot(z, np.cos(angle*z+psi), color=BLUE, lw=1.3)
    pts = obs[::2]
    right.plot([float(r["inverse_eta"]) for r in pts], [float(r["actual"]) for r in pts],
               linestyle="none", marker="o", ms=3.15, markeredgewidth=.83, mec=RUST, mfc="white")
    right.set(xlim=(7.9, 20.15), ylim=(-1.13, 1.13), yticks=(-1, 0, 1),
              xticks=(8, 10, 12, 14, 16, 18, 20), xlabel=r"Inverse parameter $1/\eta$")
    if abs(psi-3*pi/4) > 1e-13 or len(pts) != 49:
        raise ArithmeticError("Unexpected phase or sampling mesh")
    save(fig, "oscillation", "Spectral turns and a signed coefficient in a chain of length four", folder)


def interference(folder):
    fig, (left, right) = canvas(1.10, .31)
    title(left, "(a) Loss on the direct path")
    x = np.linspace(-2, 2, 1001)
    top = np.maximum(1, abs(x))
    left.fill_between(x, abs(x), top, color=FILL)
    for y in (-x, x, np.ones_like(x)):
        left.plot(x, y, color=FAINT, lw=.78, dashes=(1.55, 2))
    left.plot(x, top, color=BLUE, lw=1.95)
    left.plot([-1, 0, 1], [1, 0, 1], color=RUST, lw=1.55, dashes=(4, 1.55))
    left.plot([-1, 1], [1, 1], ls="none", marker="o", mec=DARK, mew=.78, mfc="white", ms=4)
    left.text(0., 1.36, "Two jumps", ha="center", va="center", color=BLUE, fontsize=8.3)
    left.text(0., -.38, "One jump", ha="center", va="center", color=RUST, fontsize=8.3,
              bbox=dict(boxstyle="square,pad=.06", edgecolor="none", facecolor="white"))
    left.text(0., .66, r"$1$", ha="center", va="center", color=DARK, fontsize=9.5)
    left.set(xlim=(-2, 2), ylim=(-.68, 2.18), xticks=(-2, -1, 0, 1, 2),
             xlabel=r"Position $s/d$", yticks=(0, 1, 2))
    title(right, "(b) Displacement of the zero")
    right.axhline(1, color=FAINT, lw=.9, dashes=(1.5, 2.4))
    p = rows("merging_zeros")
    if len(p) != 5:
        raise ArithmeticError("Missing merger observations")
    right.plot([float(v["exponent"]) for v in p], [float(v["shift_ratio"]) for v in p],
               ls="none", marker="o", ms=5.3, mec=BLUE, mfc="white", mew=1.24)
    right.text(8.35, 1.65, r"$(q-q_0)/[-h/(2z)]$", color=BLUE, ha="center", fontsize=10.2)
    right.text(8.0, 1.046, "Limit", color=DARK, ha="center", fontsize=8.4)
    right.set(xlim=(3.42, 12.52), ylim=(.945, 1.84), xticks=(4, 6, 8, 10, 12),
              yticks=(1, 1.25, 1.5, 1.75), xlabel=r"$\log_{10}(1/\varepsilon)$")
    save(fig, "interference", "Ordered paths and displacement of a transfer zero", folder)


def delay(folder):
    fig, (left, right) = canvas(1.06, .35)
    title(left, "(a) Threshold for the mass")
    x = np.linspace(-2.2, 2.8, 501)
    left.axhline(1, color=FAINT, lw=.72, dashes=(1.4, 2))
    for value, color, ls in ((1.4, BLUE, "-"), (1, DARK, (0, (4, 1.8))), (.7, RUST, (0, (1, 1.55)))):
        left.plot(x, value*(1+erf(x))/2, color=color, lw=1.48, ls=ls)
    left.plot(erfinv(2/1.4-1), 1, marker="o", mec=BLUE, mfc="white", mew=1., ms=4.5)
    left.text(-1.98, 1.16, r"$GJ(s)$", fontsize=10, color=DARK)
    left.set(xlim=(-2.2, 2.8), ylim=(-.045, 1.5), yticks=(0, .5, 1, 1.4),
             xticks=(-2, -1, 0, 1, 2), xlabel=r"Inner position $s=x/\sqrt{\varepsilon}$")
    title(right, "(b) A prescribed late hit")
    profiles = rows("contact_profiles")
    for den, color, ls in ((40, RUST, (0, (4.3, 1.6))), (160, BLUE, "-")):
        data = [row for row in profiles if row["denominator"] == str(den)]
        x, u, z = (np.array([float(r[key]) for r in data]) for key in ("x", "u", "z"))
        if abs(np.hypot(u[-1], z[-1])-.25) > 1e-9 or np.max(np.hypot(u[:-1], z[:-1])) >= .25:
            raise ArithmeticError("Bad terminal samples")
        right.plot(x, u, color=color, ls=ls, lw=1.55)
    x = np.linspace(0, .06, 11)
    right.plot(x, 4*x/(1+np.sqrt(1+6.4*x)), color=DARK, ls="none", marker="o", mfc="white", ms=3.3, mew=.72)
    right.text(-.014, .206, r"$u(x)$", color=DARK, fontsize=10)
    right.text(.008, .143, r"$u_*(x)$", color=DARK, fontsize=10)
    right.annotate("", xy=(.0305, .058), xytext=(.018, .136),
                   arrowprops=dict(arrowstyle="->", mutation_scale=7, lw=.65, color=DARK))
    right.set(xlim=(-.02, .063), ylim=(-.008, .26), yticks=(0, .1, .2, .25),
              xticks=(-.02, 0, .02, .04, .06), xlabel=r"Position $x$")
    right.xaxis.set_major_formatter(mpl.ticker.StrMethodFormatter("{x:g}"))
    save(fig, "delay", "Gaussian mass test and a delayed orbit on the nonzero branch", folder)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT.parent / "paper" / "figures")
    parser.add_argument("--gray", action="store_true", help="Preview in grayscale in a separate output folder")
    args = parser.parse_args()
    if args.gray:
        BLUE, RUST, FILL = "#161616", "#626262", "#e4e4e4"
    style()
    mpl.rcParams.update({"axes.labelsize": 9.3, "axes.labelpad": 2.25})
    for draw in (oscillation, interference, delay):
        draw(args.out)
