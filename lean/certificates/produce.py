"""Write the search tree and terminal masks for a single window."""

import sys
from search import Search, mix, windows


def natlist(ts):
    return "[" + ",\n ".join(map(hex, ts)) + "]"


def fp(i):
    return f"W{i:02}"


def build(i):
    w = list(windows())[i]
    s = Search(w)
    path = s.run()
    z = fp(i)
    with open("Ground/" + z + ".lean", "w") as out:
        print(
            """import Ground.Lookup
import Ground.Propagate
namespace Ground.Star."""
            + z
            + """
set_option linter.all false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def gs : List ℕ := """
            + natlist(s.gs)
            + """
def ts : List ℕ := """
            + natlist([mix(n) for n, h, t in s.templates])
            + """
def cert : Choices :=\n """
            + path.replace("(.leaf ", "\n  (.leaf ")
            + """
theorem ok : walk db ts 7 [] gs cert = true := by decide +kernel
end Ground.Star."""
            + z,
            file=out,
        )
    return s


if __name__ == "__main__":
    for i in map(int, sys.argv[1:]):
        build(i)
