"""Generate row cutoffs and masks checked by Ground.Star.row_sound."""

from functools import cache
from bisect import bisect_left
import subprocess
import sys

S = 10**8
co = list(map(int, subprocess.check_output([sys.executable, "table.py"]).split()))


def sin(x):
    return co[abs(x - 9000)]


def base(r):
    if r < 51:
        return (200 * r, 0, 200, 800 if r < 8 else 400 if r < 15 else 200)
    return (7000 + (r - 51) * 100, 0, 100, 200)


def windows():
    yield (14105, 1, 21158, 1)
    yield (16386, 480, 25719, 947)
    yield (16866, 466, 26200, 466)
    for i in range(16386, 18001, 150):
        yield (i, 150, i + 7052, 151)
        yield (14105, 1, i + 7052, 151)


def az(y, h):
    return (12000, y, 0, h)


def tops(w):
    a, b, c, d = w
    return [(18000, 0, 0, 0), az(0, 0), az(7052, 1), az(a, b), az(c, d)]


boxes = [base(i) for i in range(53)] + list(
    dict.fromkeys(a for w in windows() for a in tops(w))
)


@cache
def cut(x, w, h, y, v, k):
    e = 20 * S**2 + 4 * 10**16 * (w * w + v * v)
    r = (h + 1) // 2 + (k + 1) // 2
    pts = [(co[i] * co[j] * S, sin(i) * sin(j)) for i in (x, x + w) for j in (y, y + v)]

    def low(t):
        return min(a + b * co[min(t + r, 18000)] for a, b in pts) - e

    def high(t):
        return max(a + b * co[max(0, t - r)] for a, b in pts) + e

    def first(test):
        return bisect_left(range(18001), True, key=test)

    return (
        first(lambda t: low(t) <= S**3 // 2),
        first(lambda t: high(t) < S**3 // 2),
        first(lambda t: low(t) <= 2062 * 10**20),
    )


def mask(a, b):
    x, m, w, h = a
    y, _, v, k = b
    s, t, f = cut(x, w, h, y, v, k)
    z = 36000 + m + h // 2 - k // 2

    def ib(l, r):
        l = max(0, (l + 199) // 200)
        r = min(360, (r + 200) // 200)
        return ((1 << max(r - l, 0)) - 1) << l

    def between(l, r):
        return ib(z - r, z - l) | ib(z + l, z + r)

    def spans(l, r):
        return between(l, r) | between(36000 - r, 36000 - l)

    return (s + (t << 16) + (f << 32), spans(s, t - 1) if t else 0, spans(f, 18000))


@cache
def row(a):
    m = [mask(a, base(j)) for j in range(53)]
    return [
        sum(b << ((360 if i else 48) * j) for j, b in enumerate(u))
        for i, u in enumerate(zip(*m))
    ]


def desc(b):
    return "⟨" + ",".join(map(str, b)) + "⟩"


def code(i):
    a = boxes[i]
    n, s, l = row(a)
    b = "base " + str(i) if i < 53 else desc(a)
    return f"""def masks{i} : Masks := ⟨{hex(s)}, {hex(l)}⟩
theorem good{i} : GoodRow ({b}) masks{i} :=
  row_sound (n := {hex(n)}) (by decide) (by decide +kernel) (by decide +kernel)
"""


def write(name, idx):
    with open(name, "w") as out:
        print(
            "import Ground.Rows\nnamespace Ground.Star\nset_option maxRecDepth 8192\nset_option maxHeartbeats 800000",
            file=out,
        )
        for i in idx:
            print(code(i), file=out)
        print("end Ground.Star", file=out)


if __name__ == "__main__":
    print(len(boxes))
    write("Ground/RowData.lean", range(len(boxes)))
