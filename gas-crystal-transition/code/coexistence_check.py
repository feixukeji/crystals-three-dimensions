"""Exact finite checks for the estimates in the gas--crystal comparison."""
from fractions import Fraction as Q
from itertools import product


def exponents():
    dim, kernel, order = 3, 200, 7
    alpha, rho, cap = Q(1, 8), Q(1, 16), Q(1, 2)
    tail = kernel - dim
    assert tail == 197 and dim - tail == -194
    assert dim + 1 - 20 == -16
    assert tail > 6 and (dim + 6) == 9 < 20
    assert 1 + 4 + 1 == order - 1  # root, derivatives, distant insertion
    assert dim - 2 - 2*alpha == Q(3, 4)
    # Fill across the collar, then exchange in the strips.
    fill = rho - 1 + (1 + alpha)*cap
    assert fill == -Q(3, 8) and 8*fill < -1
    assert fill + 7*(cap - 1) < -1
    assert rho + (1 + alpha)*cap - Q(7, 8) == -Q(1, 4)
    assert dim + rho + alpha*cap + 9 - Q(192, 8) < -4
    sob = Q(dim, 4)
    assert 2 - sob == Q(5, 4)
    assert 5*sob - 2*3 < 0
    assert 2 + 5*(1 + sob + 2*rho) < 14
    assert dim + 2*rho - 16 < -5
    # Bound the total relative strip width by a sum and its integral tail.
    assert Q(3, 20)*(sum(Q(1, k*k) for k in range(2, 11)) + Q(1, 10)) < Q(1, 10)
    # Restricted flow: integrate the inherited insertion error over the torus.
    assert dim - tail < 0
    assert 2*dim < 10 < 20
    print("Kernel, derivative, wall, strip and restricted-flow powers: OK")


def fcc():
    def sq(v):
        return Q(sum(t*t for t in v) + sum(v)**2, 2)

    assert max(sq(v) for v in product((-1, 1), repeat=3)) == 6
    assert Q(20)**2 * 6 < 80**2
    assert Q(1, 8)**2 / 2 > Q(1, 64)**2
    assert 4 * 6 * 5**2 < (100 // 4)**2
    shell = [v for v in product(range(-2, 3), repeat=3) if sq(v) == 1]
    assert len(shell) == 12
    per_undirected_edge = Q(3, len(shell) // 2)
    assert per_undirected_edge == Q(1, 2)
    assert Q(2, 1) / per_undirected_edge / len(shell) == Q(1, 3)
    print("FCC chart margins and volume coefficient: OK")


if __name__ == "__main__":
    exponents()
    fcc()
