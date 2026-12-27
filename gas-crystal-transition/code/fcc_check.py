"""Finite FCC checks. Integer coordinates, squared nearest distance two."""
from fractions import Fraction
from itertools import product, combinations, permutations
from collections import Counter


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def dist2(x, y):
    d = sub(x, y)
    return dot(d, d)


def rank(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    k = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        for i in range(k+1, len(rows)):
            a = rows[i][j]/rows[k][j]
            rows[i] = [x-a*y for x, y in zip(rows[i], rows[k])]
        k += 1
    return k


def rigidity(pts):
    matrix = []
    for i, j in combinations(range(len(pts)), 2):
        if dist2(pts[i], pts[j]) == 2:
            d = sub(pts[i], pts[j])
            matrix.append([(int(l == i)-int(l == j))*x
                           for l in range(len(pts)) for x in d])
    return len(matrix), rank(matrix)


def scales():
    # Minimum cosine with a nearest neighbor at the outer edge of a good star.
    r = Fraction(132, 100)
    assert 2*Fraction(707, 1000)**2 < 1
    assert Fraction(101, 100)**2*(1+r*r-2*r*Fraction(707, 1000)) < Fraction(98, 100)**2
    assert 5*Fraction(98, 100)**2 > Fraction(21, 10)**2
    print("Outer-star gap and shell margin: OK")


if __name__ == "__main__":
    star = [x for x in product(range(-1, 2), repeat=3) if dot(x, x) == 2]
    axis = [(i, j, k) for i, j, k in product(range(-1, 2), repeat=3)
            if i*i+j*j+k*k == 1]
    shell = Counter(dist2(x, y) for x, y in combinations(star, 2))
    common = [x for x in star if dot(x, star[0]) == 1]
    fixed = sum(all(dist2(x, y) == dist2(a, b)
                    for (x, a), (y, b) in combinations(zip(common, perm), 2))
                for perm in permutations(common))
    tet = [(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    print("star pair squared distances:", sorted(shell.items()))
    print("common neighbors / symmetries:", len(common), fixed)
    print("tetrahedron / octahedron (edges, rank):", rigidity(tet), rigidity(axis))
    assert len(star) == 12 and set(shell) == {2, 4, 6, 8}
    assert len(common) == fixed == 4
    assert rigidity(tet) == (6, 6) and rigidity(axis) == (12, 12)
    scales()
