"""Tabulate the two curves in Figure 1 for TikZ (standard library only)."""
from math import exp
from pathlib import Path


def step(x):
    if x <= 0:
        return 0
    if x >= 1:
        return 1
    a, b = exp(-1/x), exp(-1/(1-x))
    return a/(a+b)


def potential(r):
    t = r - 1
    z = (r - 1.60)/.12
    bump = .01*exp(-z*z/(1-z*z)) if abs(z) < 1 else 0
    return (-1+4*t*t/(t+.00035))*step((1-4*t)/.4) + bump


def tabulate(name, points, scale):
    path = Path(__file__).resolve().parents[1]/name
    path.write_text("".join(f"{r:.9f} {scale*potential(r):.8f}\n" for r in points))


if __name__ == "__main__":
    tabulate("well.dat", [.9996504 + i*.0000001 for i in range(7)]
             + [.999651 + i*.000001 for i in range(349)]
             + [1+i*.001 for i in range(751)], 1)
    tabulate("peak.dat", [1.45+i*.001 for i in range(301)], 100)
