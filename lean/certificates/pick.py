"""Map belt cells to bit numbers. The two children of one split cell have separate rows."""

from functools import cache
from make_rows import base, row


def branch(l, r):
    if r == l + 1:
        return "masks" + str(l)
    m = (l + r) // 2
    return "(if i < %s then %s else %s)" % (m, branch(l, m), branch(m, r))


def gen():
    with open("Ground/Lookup.lean", "w") as out:
        print(
            """import Ground.Union
import Ground.RowData
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1200000
def db (i : ℕ) : Masks :=\n  """ + branch(0, 53),
            file=out,
        )
        print(
            """theorem db_ok : RowsOK db := by
  have h : ∀ r : Fin 53, GoodRow (base r) (db r) := by
    intro r
    fin_cases r""",
            file=out,
        )
        for i in range(53):
            print("    · exact good" + str(i), file=out)
        print("  exact fun i e => h ⟨i,e⟩\nend Ground.Star", file=out)


def bits(n):
    while n:
        i = n & -n
        yield i.bit_length() - 1
        n -= i


def prov():
    for r in range(51):
        step = base(r)[3] // 200
        for j in range(0, 180, step):
            if (r, j) != (35, 53):
                yield r * 360 + j


cellcodes = list(prov()) + [360 * 51 + 53, 360 * 52 + 53]
allcells = sum(1 << i for i in cellcodes)


def rot(b, j):
    _, s, l = row(b)
    return s >> (180 - j), l >> (180 - j)


@cache
def env(i):
    return rot(base(i // 360), i % 360)


def union(s):
    m = n = 0
    for i in bits(s):
        u, v = env(i)
        m |= u
        n |= v
    return m, n


def anym(s):
    a, b = s
    return a | b


if __name__ == "__main__":
    gen()
