import Mie.Balance
import Mie.Reduction
import Ground.Annulus
noncomputable section
open scoped Classical
open Ground Finset
namespace Mie
variable {m n : ℝ} {p : E} {F : Finset E} {X : Set E}

/-- No geometric hypotheses on the input. -/
theorem finite_floor (s : Steep m n) : FiniteBound m n (-6-3e-18) :=
  close_bound Ground.l12 s

theorem periodic_floor (s : Steep m n) (c : Periodic X F) :
    -6-3e-18 ≤ perParticle m n X F :=
  (finite_floor s).periodic s c

theorem crystal_floor (s : Steep m n) (x : Shape) :
    -6-3e-18 ≤ e m n x := (finite_floor s).le_crystal s x

theorem budget_bound (s : Steep m n) (ha : Apart 0.99 F) :
    (∑ p ∈ F, siteBudget m n F p) ≤ 2 * energy m n F :=
  balance Ground.l12 s ha

theorem deep_gap (s : Steep m n) (hd : Deep n F p 1.26)
    (hp : p ∈ F) (q : E) (hq : q ∈ F) (hi : 1.03 < dist p q) :
    1.26 - 25.26 * δ n ≤ dist p q := hd.gap Ground.l12 s hp hq hi

end Mie
