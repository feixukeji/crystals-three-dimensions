import Mie.Enclosure
import Mie.Uniform

noncomputable section
open scoped Classical
open Ground
namespace Mie
variable {m n : ℝ} {x : Shape}

/-- Global minimization over all positive horizontal and vertical scales.
Every HCP minimizer is compressed along the vertical axis. -/
theorem axis_of_min (s : Steep m n) (h : ∀ y, e m n x ≤ e m n y) : b x < a x :=
  Hcp.axis Ground.l12 s h

theorem relaxation (s : Steep m n) :
    ∃ x, (∀ y, e m n x ≤ e m n y) ∧ b x < a x ∧
      -6-3e-18 ≤ e m n x ∧ e m n x < e m n 0 ∧ e m n 0 < -6 ∧
      Periodic (P x) {0,d x} ∧ Attained m n x := by
  obtain ⟨x,h⟩ := Hcp.global_min Ground.l12 s
  have ht : e m n x < e m n 0 := by
    apply lt_of_le_of_ne (h 0)
    intro he
    have hb := axis_of_min s (x := 0) (fun y => he.ge.trans (h y))
    simp [a,b] at hb
  exact ⟨x,h,axis_of_min s h,crystal_floor s x,ht,Hcp.ideal_upper s,P_periodic x,attained s x⟩

theorem axis_of_finite (s : Steep m n) (h : FiniteBound m n (e m n x)) : b x < a x :=
  axis_of_min s (h.le_crystal s)

end Mie
