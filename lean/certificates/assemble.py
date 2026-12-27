"""Emit the Lean terminal graph and palette certificates for a search tree."""

import sys
from produce import fp
from search import Search, lst, mix, rel, windows
from make_rows import boxes


def vec(items):
    return "![" + ",\n  ".join(items) + "]"


def finish(i):
    w = list(windows())[i]
    s = Search(w)
    s.run()
    out = []

    def emit(t):
        out.append(t)

    nm = fp(i)
    emit(f"""import Ground.Cells
import Ground.{nm}
namespace Ground.Star.{nm}
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.all false
def w : Box × Box := (az {w[0]} {w[1]},az {w[2]} {w[3]})""")
    good = ["good" + str(boxes.index(b)) for b in s.top]
    masks = ["masks" + str(boxes.index(b)) for b in s.top]
    emit("def roots : Fin 5 → Masks := " + vec(masks))
    emit("lemma roots_ok (i : Fin 5) : GoodRow (headBox w i) (roots i) := by\n  fin_cases i")
    for h in good:
        emit("  · exact " + h)
    emit("lemma colors : Palette gs := by")
    for m in s.gs:
        emit(f"  apply paletteCons {lst(m)} (by decide +kernel)")
    emit("  intro _ h; cases h")
    if s.templates:
        for j, a in enumerate(s.top):
            r = [rel(a, b) if j != k else 0 for k, b in enumerate(s.top)]
            l = sum(1 << k for k, t in enumerate(r) if t & 1)
            u = sum(1 << k for k, t in enumerate(r) if t & 2)
            emit(f"""def top{j} := spike {j} {masks[j]} {l} {u}
lemma top{j}_ok {{z f}} (p : Places db z w f) :
    Tracks (board w f) (nums z) top{j} :=
  p.spike {j} {masks[j]} {l} {u} {good[j]} (by decide +kernel)""")
    for k, (ns, b, e) in enumerate(s.templates):
        tags = [f"top{j}" for j in range(5)] + [f"group db {hex(n)} {lst(n)}" for n in ns]
        emit(f"def map{k} : I → Bucket := " + vec([tags[e.index(j)] for j in range(12)]))
        emit(f"""lemma end{k} : Closed w {hex(mix(ns))} := by
  refine close map{k} {str(bool(b)).lower()} ?_ (by decide +kernel) (by decide +kernel)
  intro z f p i
  fin_cases i""")
        for j in range(12):
            a = e.index(j)
            if a < 5:
                emit(f"  · exact top{a}_ok p")
            else:
                emit(f"  · exact p.group {hex(ns[a-5])} {lst(ns[a-5])}")
    emit("""theorem checked : gridWindow w := by
  apply checkWindow w (by decide +kernel) cells full roots roots_ok gs ts colors
    (by decide +kernel) _ cert ok
  intro t ht""")
    if s.templates:
        emit("  simp only [ts,List.mem_cons,List.not_mem_nil,or_false] at ht")
        emit("  rcases ht with " + " | ".join("rfl" for _ in s.templates))
        for k in range(len(s.templates)):
            emit(f"  · exact end{k}")
    else:
        emit("  cases ht")
    emit("end Ground.Star." + nm)
    with open(f"Ground/Check{i:02}.lean", "w") as f:
        print("\n".join(out), file=f)


if __name__ == "__main__":
    for i in map(int, sys.argv[1:]):
        finish(i)
