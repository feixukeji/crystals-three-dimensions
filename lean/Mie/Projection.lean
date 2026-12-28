import Ground.ChartStar

/-! Projection estimate for the plane of two short bonds and the
difference of the two sites to be compared. -/
noncomputable section
open scoped RealInnerProductSpace
open Ground (E)
namespace Mie
set_option maxHeartbeats 900000

structure Probe (a b c : E) : Prop where
  aa : ⟪a,a⟫ = 1
  bb : ⟪b,b⟫ = 1
  cc : 1.58 ≤ ⟪c,c⟫
  ab : |⟪a,b⟫| ≤ 0.501
  ac : |⟪a,c⟫| ≤ 0.001
  bc : |⟪b,c⟫| ≤ 0.501

namespace Probe
variable {a b c : E} (h : Probe a b c)

private lemma cross (x y : ℝ) {r u v t : ℝ} (hr : 0 < r) (hu : 0 ≤ u)
    (hv : r*v = u) (hl : |t| ≤ u) : -(r*u*x^2+v*y^2) ≤ 2*x*y*t := by
  have ht := mul_le_mul_of_nonneg_left hl (abs_nonneg (x*y))
  rw [← abs_mul] at ht
  have hb : 2*r*|x*y| ≤ (r*x)^2+y^2 := by
    rw [← abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hr),← abs_mul,abs_le]
    constructor <;> nlinarith [sq_nonneg (r*x+y),sq_nonneg (r*x-y)]
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_left ht hr.le, mul_le_mul_of_nonneg_left hb hu,
    mul_le_mul_of_nonneg_left (neg_le_abs (x*y*t)) hr.le,congrArg (fun a : ℝ => a*y^2) hv]

include h
lemma form (i j k : ℝ) : 0.25*(i^2+j^2+k^2) ≤ ‖i • a+j • b+k • c‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm a b,real_inner_comm a c,real_inner_comm b c,h.aa,h.bb]
  linarith only [cross i j (r := 1.4) (v := 0.501/1.4) (by norm_num) (by norm_num) (by norm_num) h.ab,
    cross i k (r := 1) (v := 0.001) (by norm_num) (by norm_num) (by norm_num) h.ac,
    cross j k (r := 0.7) (v := 0.501/0.7) (by norm_num) (by norm_num) (by norm_num) h.bc,
    mul_le_mul_of_nonneg_left h.cc (sq_nonneg k),sq_nonneg i,sq_nonneg j,sq_nonneg k]

lemma span (x : E) : ∃ i j k : ℝ, x = i • a+j • b+k • c := by
  let f := Ground.Star.frame a b c
  have ker (y : E) (e : f y = 0) : y = 0 := by
    obtain ⟨i,j,k,rfl⟩ := Ground.Star.vec_surj y
    rw [show f = Ground.Star.frame a b c from rfl,Ground.Star.frame_vec] at e
    have t := h.form i j k
    rw [e,norm_zero] at t
    have hi : i = 0 := by nlinarith [sq_nonneg j,sq_nonneg k]
    have hj : j = 0 := by nlinarith [sq_nonneg i,sq_nonneg k]
    have hk : k = 0 := by nlinarith [sq_nonneg i,sq_nonneg j]
    ext l; fin_cases l <;> simp [Ground.vec,hi,hj,hk]
  have inj : Function.Injective f := fun y z e =>
    sub_eq_zero.mp (ker _ (by rw [map_sub,e,sub_self]))
  obtain ⟨y,rfl⟩ := LinearMap.injective_iff_surjective.mp inj x
  obtain ⟨i,j,k,rfl⟩ := Ground.Star.vec_surj y
  exact ⟨i,j,k,Ground.Star.frame_vec _ _ _ _ _ _⟩

lemma projections (x : E) :
    0.25*‖x‖^2 ≤ ⟪a,x⟫^2 + ⟪b,x⟫^2 + ⟪c,x⟫^2 := by
  obtain ⟨i,j,k,he⟩ := h.span x
  have u := h.form i j k
  rw [← he] at u
  have e : i*⟪a,x⟫ + j*⟪b,x⟫ + k*⟪c,x⟫ = ‖x‖^2 := by
    have he' := congrArg (fun z : E => ⟪z,x⟫) he
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at he'
    exact he'.symm
  linarith only [u,e,sq_nonneg (⟪a,x⟫-0.25*i),sq_nonneg (⟪b,x⟫-0.25*j),
    sq_nonneg (⟪c,x⟫-0.25*k)]

lemma bound {x : E} {u v w R : ℝ}
    (hx : |⟪a,x⟫| ≤ u) (hy : |⟪b,x⟫| ≤ v) (hz : |⟪c,x⟫| ≤ w)
    (hr : 0 ≤ R) (hp : u^2+v^2+w^2 ≤ 0.25*R^2) : ‖x‖ ≤ R := by
  have t {v w : ℝ} (h : |v| ≤ w) : v^2 ≤ w^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h _
  apply (sq_le_sq₀ (norm_nonneg _) hr).mp
  linarith only [h.projections x,t hx,t hy,t hz,hp]
end Probe
end Mie
