# Crystals in three dimensions

Xulei Sun · Yale University · xulei.sun@yale.edu

- [Twelve neighbors in a sphere packing and FCC ground states in Lean](twelve-neighbors/main.pdf) gives a proof of the local classification, the passage to hexagonal layers, and the ground-state application. [LaTeX source](twelve-neighbors/main.tex) · [Source archive](twelve-neighbors/source.zip).
- [A first-order gas–crystal transition for a radial pair potential in three dimensions](gas-crystal-transition/main.pdf) treats the finite-temperature problem as well. The [paper directory](gas-crystal-transition/) includes the sources, figure data and exact arithmetic checks. [Zenodo record](https://doi.org/10.5281/zenodo.25692425).
- [lean/](lean/) contains the proofs in Lean 4.37.0, including the finite certificates. The energy theorems cover the unperturbed potentials at zero pressure and zero temperature in Section 3 of the gas–crystal paper. The finite-temperature transition is outside the formalization.
- [lean/Mie](lean/Mie/) proves that slightly compressed hexagonal close packing is the ground state of steep Lennard–Jones potentials. This is the zero-temperature result for periodic configurations in the paper *Selection of close-packed crystals at low temperature*.

## Theorems

The contact distance is one. See [Statement.lean](lean/Ground/Statement.lean) for the definitions and [Main.lean](lean/Ground/Main.lean) for the final applications.

| Result | Lean declaration | Statement |
| --- | --- | --- |
| Twelve unit vectors with chord lengths one or at least 1.26 form an FCC or HCP star up to an orthogonal map | [Ground.stars](lean/Ground/Complete.lean) | Ground.Stars |
| Hales's weighted bound in the closed annulus from 1 to 1.26 | [Ground.l12](lean/Ground/Annulus.lean) | Ground.L12 |
| Every packing with twelve contacts at every site is a disjoint union of complete hexagonal layers | [Ground.layersProved](lean/Ground/Main.lean) | Ground.Layers |
| Positive bump, any γ > 0 | Ground.plusProved | Ground.Result with energy −6 |
| Explicit potential with hard core 0.99965 | Ground.explicitProved | Ground.Result with energy −6 |
| Attractive tail, all sufficiently small ε > 0 | Ground.minusProved | Ground.Result with energy −6 − 21ε |

`Ground.Result` gives the lower bound for every admissible finite set and every full-rank periodic configuration, equality among periodic configurations exactly for rigid images of the face-centered cubic lattice, and convergence along an increasing finite exhaustion of that lattice. The number of points in a period cell is arbitrary. `Ground.Slack` gives the parameter condition. [Conventions.lean](lean/Ground/Conventions.lean) identifies the even-sum lattice, supplies a one-point cell and verifies the range cutoff.

The [layer proof](lean/Ground/Layers.lean) constructs parallel layers at successive heights using [Sheet.next](lean/Ground/Stack.lean) and `Sheet.levels`. The final proposition allows a separate isometry for each layer. The local classification can be checked independently of the annulus bound.

### Hexagonal close packing for steep Lennard–Jones potentials

For real exponents $m>n\ge 200$ with $m\ge 2n$ or $n\ge 1000$, let

$$V(r)=\frac{n r^{-m}-m r^{-n}}{m-n}.$$

[Mie.statement](lean/Mie/Conclusion.lean) proves `Mie.Statement`, defined in [Mie/Statement.lean](lean/Mie/Statement.lean). For every such pair of exponents there is a hexagonal close packing $P$ with these properties.

- The distance between neighboring layers of $P$ is less than $\sqrt{2/3}$ times the spacing within a layer.
- Every nonempty finite set of $N$ points has energy at least $N e(P)$, where $e(P)$ is the energy per particle of $P$. No minimum distance is assumed.
- Every full-rank periodic configuration has energy per particle at least $e(P)$, with equality exactly for the images of $P$ under Euclidean isometries. The number of points in a period cell is arbitrary, and the energy sums converge absolutely.
- The bound is attained in the limit along an increasing finite exhaustion of $P$.

[Mie.global_defect](lean/Mie/Conclusion.lean) strengthens the finite bound for sets with distances at least 0.99. It adds $0.38\,(8/3)^{-n/2}$ times the total defect. A site contributes one if it does not have exactly twelve neighbors within distance 1.03, all at distance one up to $0.0002/n$, and one if it is a cubic site in a regular neighborhood. A site far from both contributes the squared deviations of its squared nearest-neighbor lengths from those of $P$. The proof uses `Ground.l12`, the star certificates below and Mathlib.

## Reproduce the proofs

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root, with network access for missing dependencies, run

```sh
cd lean
export LEAN_NUM_THREADS=1
lake build
```

The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean and Mathlib v4.37.0 and the [Lean subdirectory of kepler-lean4](https://github.com/lispc/kepler-lean4/tree/4bd3f46f003db3ce6f634c06333988375ddad082/lean) at `4bd3f46f003db3ce6f634c06333988375ddad082`. For a fresh installation, `lake exe cache get` before the build can save time by fetching Mathlib artifacts. Lake builds the imported Kepler modules as needed. All generated Lean data are included.

The default target runs [Audit.lean](lean/Audit.lean), which displays the eight main declarations and checks the transitive axioms of each against `propext`, `Classical.choice` and `Quot.sound`. To display the audit again, run `lake env lean Audit.lean`. To build just the local classification and its imports, run `lake build +Ground.Complete`. For the hexagonal ground states, run `lake build Mie`.

### Measured build

On a shared x86-64 Linux host with `LEAN_NUM_THREADS=1`, a clean `lake build` without `Mie` compiled 104 modules and passed the six `Ground` axiom checks. The test used Lake package overrides in the test directory to reuse prebuilt Mathlib, its dependencies and kepler-lean4. It started with no build products from this project. The measurements exclude downloading and compiling dependencies.

| Measurement | Result |
| --- | ---: |
| Wall time | 15 min 59 s |
| User + system CPU time | 448 s |
| Maximum resident set size reported by GNU time | 4,304,976 KiB (4.11 GiB) |
| Project build directory | 400 MiB |

With `LEAN_NUM_THREADS=2`, the 114 modules of `Mie` then took 8 min 37 s of wall time and 280 s of CPU time, with a maximum resident set size of 3.0 GiB. This run also passed all eight axiom checks. The complete build directory takes 780 MiB.

The build can report an exponentiation threshold warning in `Ground/Union.lean` for a 19,080-bit mask. The proof uses a bit identity and completes with the default threshold. Lake can also replay warnings from dependencies.

## Certificate checks

The proof reduces the geometry to [Ground.Star.Grid](lean/Ground/Grid.lean). [Complete.lean](lean/Ground/Complete.lean) uses 25 window proofs. Lean checks integer comparisons, bit sets, case splits and the final graph labels by kernel reduction. The Python and C++ programs are optional. Run the following in `lean/` on Linux with Bash, Python 3.10 or later (standard library) and GNU C++17 with 128-bit integers.

```sh
bash certificates/check_data.sh
mkdir -p .lake
g++ -std=c++17 -O3 certificates/integer.cpp -o .lake/integer
python3 certificates/table.py | .lake/integer
g++ -std=c++17 -O3 certificates/verify.cpp -o .lake/verify
.lake/verify
```

- The shell script regenerates 54 modules in a temporary directory and compares each with the supplied source. All 54 matched in 10.2 seconds with Python 3.11.11.
- `integer.cpp` enumerates cliques using the same 7,471 boxes and integer cosine table as the proof. Its per-window numbers are the candidate count including five specified boxes, search calls and leaves. It checks the totals `FCC 1846263 HCP 2151654`. These count box selections, including overlaps between windows.
- `verify.cpp` starts with 7,470 boxes and uses a separate cosine approximation. It excludes one additional leaf by subdivision and gives the same two totals with `refined 1`. The two C++ runs took 10.3 and 7.6 seconds respectively with GCC 11.5.0, excluding compilation.

## Papers

From the repository root, with a full TeX Live installation, run

```sh
(cd twelve-neighbors && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
cd gas-crystal-transition
python3 code/fcc_check.py
python3 code/well_check.py
python3 code/coexistence_check.py
python3 code/figures.py
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The first three scripts check the finite calculations. The fourth regenerates `peak.dat` and `well.dat`. They use the Python standard library.

## Dependencies and licenses

[Scale.lean](lean/Ground/Scale.lean) converts units. [Annulus.lean](lean/Ground/Annulus.lean) adapts part of Zhuo Zhang's `Kepler.Text.Capstone` and uses the nonlinear, fan, hypermap and linear programming results imported through `Kepler.Assembly` to prove the annulus bound. This is the only mathematical input from kepler-lean4. The local star proof uses Mathlib alone.

Copyright 2026 Xulei Sun. The original code is under Apache-2.0 and the papers are under CC BY 4.0. See [LICENSE](LICENSE) and the [MIT notice for kepler-lean4](lean/LICENSE.kepler).
