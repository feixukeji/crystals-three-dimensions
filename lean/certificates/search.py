"""Generate certificates for the binary constraints. Lean checks the output."""

from pick import allcells, bits, env, rot, anym, union
from make_rows import cut, windows, tops
from functools import reduce
from operator import or_


def mix(ss):
    return reduce(or_, ss, 0)


def model(hcp):
    v = [(3, 0, 0), (0, 3, 0), (-3, 3, 0), (-3, 0, 0), (0, -3, 0), (3, -3, 0)]
    for s in [1, -1]:
        z = 1 if hcp else s
        v.extend([(z, z, s), (-2 * z, z, s), (z, -2 * z, s)])

    def d(p, q):
        i, j, k = [x - y for x, y in zip(p, q)]
        return i * i + j * j + i * j + 6 * k * k

    return [[int(d(x, y) == 9) for y in v] for x in v]


models = [model(False), model(True)]


def rel(a, b):
    x, m, w, h = a
    y, n, v, k = b
    l, r, t = cut(x, w, h, y, v, k)
    d = abs(m + h // 2 - n - k // 2)
    d = min(d, 36000 - d)
    return int(l <= d < r) + 2 * int(d >= t)


def getiso(ds, top, links):
    g = [[0] * 12 for _ in range(12)]
    for i in range(12):
        if i < 5:
            u, v = links[i]
        else:
            u, v = union(ds[i - 5])
        for j in range(i + 1, 12):
            if j < 5:
                a = rel(top[i], top[j])
            else:
                a = int(bool(u & ds[j - 5])) + 2 * int(bool(v & ds[j - 5]))
            if a in (0, 3):
                return
            g[i][j] = g[j][i] = int(a == 1)
    if not all(sum(gi) == 4 for gi in g):
        return

    def iso(m, t=()):
        i = len(t)
        if i == 12:
            return t
        for j in range(12):
            if j not in t and all(m[j][l] == g[i][k] for k, l in enumerate(t)):
                r = iso(m, t + (j,))
                if r:
                    return r

    for i, m in enumerate(models):
        t = iso(m)
        if t:
            return i, t


def num(is_):
    return sum(i << (16 * k) for k, i in enumerate(is_))


def lst(b):
    if not b:
        return "[]"
    return "(unpackList %d %s)" % (b.bit_count(), hex(num(bits(b))))


class Search:
    def __init__(self, w):
        self.w = w
        self.top = tops(w)
        self.links = [rot(a, 0) for a in self.top]
        cand = allcells
        for t in self.links:
            cand &= anym(t)
        # Use a south cap and six middle sectors first. Color the remainder
        # greedily. Independence of every color is rechecked in Lean.
        gs = [0] * 7
        for i in bits(cand):
            r, j = divmod(i, 360)
            if r >= 35:
                continue
            gs[0 if r < 14 else 1 + j // 30] |= 1 << i
            cand ^= 1 << i
        while cand:
            g = 0
            avail = cand
            while avail:
                a = avail & -avail
                g |= a
                cand ^= a
                avail ^= a
                avail &= ~anym(env(a.bit_length() - 1))
            gs.append(g)
        for g in gs:
            assert not (g & anym(union(g)))
        self.gs = gs
        self.templates = []
        self.stats = [0, 0, 0, 0, 0]

    def solved(self, ss):
        for k, (ns, _, _) in enumerate(self.templates):
            if mix(ss) & ~mix(ns) == 0:
                return k
        tag = getiso(ss, self.top, self.links)
        if not tag:
            return -1
        h, e = tag
        for k, (ns, b, t) in enumerate(self.templates):
            if h != b:
                continue
            # Merge two terminal regions when the seven domains, in order,
            # still give independent sets and force a single graph.
            if not all(ss[i] & ns[i] or e[i + 5] == t[i + 5] for i in range(7)):
                continue
            new = [u | v for u, v in zip(ss, ns)]
            if sum(map(int.bit_count, new)) != mix(new).bit_count():
                continue
            if any(m & anym(union(m)) for m in new):
                continue
            out = getiso(new, self.top, self.links)
            if out:
                self.templates[k] = (new, *out)
                return k
        self.templates.append((ss, h, e))
        return len(self.templates) - 1

    def solve(self, gs, U, todo=127):
        """Propagate constraints on the seven occupied colors. U contains
        all surviving cells. Split an unresolved domain at its median bit."""

        self.stats[0] += 1
        steps = []
        while todo:
            j = min(bits(todo), key=lambda i: (U & gs[i]).bit_count())
            m = U & gs[j]
            if not m:
                result = f"(.empty {j})"
                break
            V = U & (m | anym(union(m)))
            todo ^= 1 << j
            if U == V:
                continue
            todo |= sum(1 << k for k, g in enumerate(gs) if g & (U ^ V))
            steps.append((j, m))
            U = V
        else:
            ss = [U & g for g in gs]
            assert all(ss)
            k = self.solved(ss)
            if k >= 0:
                self.stats[1] += 1
                result = f"(.done {k})"
            else:
                j = min(
                    (i for i in range(7) if ss[i].bit_count() > 1),
                    key=lambda i: ss[i].bit_count(),
                )
                n = list(bits(ss[j]))[ss[j].bit_count() // 2]
                m = ss[j] & ((1 << n) - 1)
                left = self.solve(gs, U & (m | anym(union(m))))
                right = self.solve(gs, U ^ m)
                result = f"(.split {j} {n} {lst(m)} {left} {right})"
        for j, m in reversed(steps):
            self.stats[2] += 1
            self.stats[3] += m.bit_count()
            result = f"(.step {j} {lst(m)} {result})"
        return result

    def walk(self, gs, n, taken):
        """All sublists of seven colors. Lean proves that every clique
        uses at least seven different colors and checks the resulting tree."""

        if len(gs) < n:
            return ".skip"
        if n == 0:
            return "(.leaf " + self.solve(taken, mix(taken)) + ")"
        return (
            "(.fork "
            + self.walk(gs[1:], n - 1, [gs[0]] + taken)
            + " "
            + self.walk(gs[1:], n, taken)
            + ")"
        )

    def run(self):
        res = self.walk(self.gs, 7, [])
        print(self.w, len(self.gs), self.stats, len(self.templates), len(res), flush=True)
        return res


if __name__ == "__main__":
    for w in windows():
        Search(w).run()
