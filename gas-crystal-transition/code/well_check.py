"""Exact arithmetic for the wells and triangular-layer counts in Sections 1 and 3."""

from collections import Counter
from fractions import Fraction as F
from itertools import product


def layer(offset, height):
    """Squared distances up to 4 to a layer at height * sqrt(2/3)."""
    ans = Counter()
    # i^2+ij+j^2 >= (i^2+j^2)/2; |integer index| >= 4 is impossible.
    for i, j in product(range(-3, 4), repeat=2):
        a, b = 3*i + offset, 3*j + offset
        q = F(a*a + a*b + b*b + 6*height**2, 9)
        if 0 < q <= 4:
            ans[q] += 1
    return ans


def shells():
    middle, adjacent = layer(0, 0), layer(1, 1)
    same, other = layer(0, 2), layer(1, 2)
    assert layer(-1, 1) == adjacent and layer(-1, 2) == other
    assert middle == {1: 6, 3: 6, 4: 6}
    assert adjacent == {1: 3, 2: 3, 3: 6}
    assert same == {F(8, 3): 1, F(11, 3): 6}
    assert other == {3: 3, 4: 3}
    assert 3 < F("1.77")**2 < F("1.86")**2 < F(11, 3)
    assert 2 < F("1.48")**2 < F(8, 3) < F("1.72")**2 < 3
    for last in (same, other):
        counts = middle + adjacent + adjacent + last + last
        print("squared radius, multiplicity:", sorted(counts.items()))
    # Exact count for all possible pairs of second layers.
    for top, bottom in product((same, other), repeat=2):
        counts = middle + adjacent + adjacent + top + bottom
        inside = sum(n for q, n in counts.items() if q <= 3)
        assert inside == 42 - 2*counts[F(8, 3)]


def example(p, d, s):
    d, s = F(d), F(s)
    slack = s*(F(".26")*(1-d) - 13*d*(1+F(1, p))) - 1
    assert slack > 0
    assert 1/s < F(".26")*(1-d)-d
    print("p, d, s:", p, d, s, "slack:", slack, "outer width:", 1/s)
    return slack


def widths():
    d, s = F(".00035"), F(4)
    assert example(1, d, s) == F(".003236")
    h = 1/(2*s)
    assert F(".12569")**2 < h*h+4*h*d < F(".12570")**2
    # W < 0 from 1+t_minus up to 1+1/s; bracket -t_minus.
    for u, sign in [(F(".000349"), -1), (F(".00035"), 1)]:
        assert sign*(s*u*u + u - d) > 0
    assert example(4, ".005", 6) == F(".0647")
    assert example(4, ".01", 11) == F(".0439")
    # p=4: on the uncut part, sign equals sign of V+1/2.
    d, s = F(".005"), F(6)
    for t, sign in [("-.0034", 1), ("-.0032", -1),
                    (".0845", -1), (".0846", 1)]:
        t = F(t)
        assert -d < t and s*t < F(".6")
        assert sign*(s*(t-d/4 + d**5/(4*(d+t)**4))-F(1, 2)) > 0
    print("Width brackets OK (all inequalities exact).")


if __name__ == "__main__":
    shells()
    widths()
