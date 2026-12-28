import Mie.Projection
noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E)
open Ground.Star
namespace Mie.Star

set_option maxHeartbeats 900000

/-- Input for reconstruction, expressed in direction cosines. -/
structure Gram (h : Bool) (v : I → E) (t : ℝ) : Prop where
  lo : 0 ≤ t
  hi : t ≤ 0.000001
  unit : ∀ i, ⟪v i,v i⟫ = 1
  edge : ∀ i j, D h i j = 9 → |⟪v i,v j⟫ - 1/2| ≤ 2.1*t
  sq : ∀ i j, D h i j = 18 → |⟪v i,v j⟫| ≤ 8.2*t
  far : ∀ i j, 9 < D h i j → ⟪v i,v j⟫ ≤ 0.20624

namespace Gram
variable {h : Bool} {v : I → E} {t : ℝ} (g : Gram h v t) {p a c b : I}
include g

lemma test (pa : D h p a = 9) (pc : D h p c = 9) (pb : D h p b = 9)
    (ac : 9 < D h a c) (bc : |⟪v b,v c⟫ - ⟪v b,v a⟫| ≤ 0.501) :
    Probe (v p) (v b) (v c-v a) := by
  refine ⟨g.unit _,g.unit _,?_,?_,?_,?_⟩
  · rw [real_inner_self_eq_norm_sq,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq,g.unit,g.unit,real_inner_comm (v a)]
    linarith only [g.far a c ac]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp (g.edge _ _ pb),g.hi]
  · rw [inner_sub_right,abs_le]
    constructor <;> linarith only [abs_le.mp (g.edge _ _ pa),abs_le.mp (g.edge _ _ pc),g.hi]
  · rwa [inner_sub_right]

lemma turn (p a c b : I) (hs : D h p a = 9 ∧ D h p c = 9 ∧ D h p b = 9 ∧
    D h b a = 9 ∧ D h b c = 18 ∧ 9 < D h a c) :
    dist (v c) (v p - v a) ≤ 28*t := by
  obtain ⟨pa,pc,pb,ba,bc,ac⟩ := hs
  have h₁ := abs_le.mp (g.edge _ _ pa)
  have h₂ := abs_le.mp (g.edge _ _ pc)
  have h₃ := abs_le.mp (g.edge _ _ pb)
  have h₄ := abs_le.mp (g.edge _ _ ba)
  have h₅ := abs_le.mp (g.sq _ _ bc)
  have f := g.test pa pc pb ac (by rw [abs_le]; constructor <;> linarith only [g.hi,h₄,h₅])
  rw [dist_eq_norm_sub]
  refine f.bound (u := 4.2*t) (v := 12.4*t) (w := 4.2*t) (by
    rw [inner_sub_right,inner_sub_right,g.unit,abs_le]
    constructor <;> linarith only [h₁,h₂]) ?_ ?_ (by linarith [g.lo]) ?_
  · rw [inner_sub_right,inner_sub_right,real_inner_comm (v p),abs_le]
    constructor <;> linarith only [h₃,h₄,h₅]
  · simp only [inner_sub_left,inner_sub_right,g.unit,real_inner_comm (v p) (v a),
      real_inner_comm (v p) (v c),real_inner_comm (v a) (v c),abs_le]
    constructor <;> linarith only [h₁,h₂]
  · nlinarith [sq_nonneg t]

omit g in
lemma cap (u : Gram true v t) :
    dist (v 9) ((2/3:ℝ) • (v 0+v 1) - v 6) ≤ 20*t := by
  have a := abs_le.mp (u.edge 0 6 (by decide))
  have b := abs_le.mp (u.edge 0 9 (by decide))
  have c := abs_le.mp (u.edge 0 1 (by decide))
  have d := abs_le.mp (u.edge 1 6 (by decide))
  have e := abs_le.mp (u.edge 1 9 (by decide))
  have f := u.test (p := 0) (a := 6) (c := 9) (b := 1)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [abs_le]; constructor <;> linarith only [u.hi,d,e])
  rw [dist_eq_norm_sub]
  apply f.bound (u := 5.6*t) (v := 5.6*t) (w := 5.6*t) _ _ _ (by linarith [u.lo])
    (by nlinarith [sq_nonneg t])
  all_goals
    simp only [inner_sub_left,inner_sub_right,inner_add_right,real_inner_smul_right,
      u.unit,real_inner_comm (v 0) (v 1),real_inner_comm (v 0) (v 6),real_inner_comm (v 0) (v 9),
      real_inner_comm (v 1) (v 6),real_inner_comm (v 1) (v 9),real_inner_comm (v 6) (v 9),abs_le]
    constructor <;> linarith only [a,b,c,d,e]
end Gram
end Mie.Star
