"""Regenerate the two distance matrices and witnesses for both local graph types."""

from itertools import permutations


def distance(hcp):
    points = [(3, 0, 0), (0, 3, 0), (-3, 3, 0), (-3, 0, 0), (0, -3, 0), (3, -3, 0)]
    for sign in (1, -1):
        t = 1 if hcp else sign
        points.extend([(t, t, sign), (-2 * t, t, sign), (t, -2 * t, sign)])

    def d(i, j):
        a, b, c = (x - y for x, y in zip(points[i], points[j]))
        return a * a + a * b + b * b + 6 * c * c

    return d


t = range(12)
print("""import Ground.Gram

noncomputable section
open scoped RealInnerProductSpace Classical
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048
abbrev I := Fin 12
""")
for h in (0, 1):
    d = distance(h)
    print(
        "def dist"
        + str(h)
        + " : I → I → ℕ :=\n  !["
        + ",\n    ".join("![" + ",".join(str(d(i, j)) for j in t) + "]" for i in t)
        + "]\n"
    )
print("""def D (h : Bool) := if h then dist1 else dist0

def Alt (h : Bool) (p a b c d : I) :=
  D h p a = 9 ∧ D h p b = 9 ∧ D h p c = 9 ∧ D h p d = 9 ∧
  D h a b = 9 ∧ D h c d = 9 ∧ D h b c = 18 ∧ D h d a = 18 ∧
  D h a c = 27 ∧ D h b d = 27
def Adj (h : Bool) (p a b c d : I) :=
  D h p a = 9 ∧ D h p b = 9 ∧ D h p c = 9 ∧ D h p d = 9 ∧
  D h a b = 9 ∧ D h b c = 9 ∧ D h c d = 18 ∧ D h d a = 18 ∧
  D h a c = 24 ∧ D h b d = 27

instance (h : Bool) (p a b c d : I) : Decidable (Alt h p a b c d) := by unfold Alt; infer_instance
instance (h : Bool) (p a b c d : I) : Decidable (Adj h p a b c d) := by unfold Adj; infer_instance

lemma symmetric : ∀ h i j, D h i j = D h j i := by decide +kernel

lemma complement : ∀ h i j, D h i j = 18 → ∃ u v,
    D h u v = 18 ∧ D h i u = 9 ∧ D h i v = 9 ∧ D h j u = 9 ∧ D h j v = 9 := by
  decide +kernel

lemma turns (h : Bool) (i j : I) (sq : D h i j = 18) :
    (∃ p a d, Alt h p a i j d) ∨
    (∃ p a b, Adj h p a b i j) ∨ (∃ p a b, Adj h p a b j i) := by""")
# explicit witnesses via Finset membership implication for each graph
for h in (0, 1):
    d = distance(h)
    H = str(bool(h)).lower()
    print("  " + ("cases h" if h == 0 else ""))
    print("  · have cases : ∀ i j, D " + H + " i j = 18 →")
    pairs = [(i, j) for i in t for j in t if d(i, j) == 18]
    print(
        "      "
        + " ∨\n      ".join("(i = %d ∧ j = %d)" % (i, j) for i, j in pairs)
        + " := by decide +kernel"
    )
    print("    rcases cases i j sq with " + " | ".join(["⟨rfl,rfl⟩"] * len(pairs)))

    def turn(i, j):
        for p, a, b in permutations(t, 3):
            x, y, z, w = a, i, j, b
            if all(d(p, k) == 9 for k in [x, y, z, w]) and [
                d(x, y),
                d(z, w),
                d(y, z),
                d(w, x),
                d(x, z),
                d(y, w),
            ] == [9, 9, 18, 18, 27, 27]:
                return 0, p, a, b
            for r, (x, y, z, w) in enumerate([(a, b, i, j), (a, b, j, i)]):
                if all(d(p, k) == 9 for k in [x, y, z, w]) and [
                    d(x, y),
                    d(y, z),
                    d(z, w),
                    d(w, x),
                    d(x, z),
                    d(y, w),
                ] == [9, 9, 18, 18, 24, 27]:
                    return r + 1, p, a, b

    for i, j in pairs:
        r, p, a, b = turn(i, j)
        print(
            "    · "
            + ["left", "right; left", "right; right"][r]
            + "; exact ⟨%d,%d,%d,by decide⟩" % (p, a, b)
        )
print("end Ground.Star")
