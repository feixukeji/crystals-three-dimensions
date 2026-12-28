import Ground.ChartStar

/-! A lower bound on the Gram form of three almost orthogonal half-axes.
The proof only needs a three-dimensional linear injection. -/
noncomputable section
open scoped RealInnerProductSpace
open Ground (E)
namespace Mie
set_option maxHeartbeats 700000

structure Axes (a b c : E) : Prop where
  aa : 0.39 ≤ ‖a‖^2
  bb : 0.39 ≤ ‖b‖^2
  cc : 0.39 ≤ ‖c‖^2
  ab : |⟪a,b⟫| ≤ 0.005
  ac : |⟪a,c⟫| ≤ 0.005
  bc : |⟪b,c⟫| ≤ 0.005

namespace Axes
variable {a b c : E} (h : Axes a b c)
include h

lemma cycle : Axes b c a := ⟨h.bb,h.cc,h.aa,h.bc,
  by rw [real_inner_comm]; exact h.ab,by rw [real_inner_comm]; exact h.ac⟩

omit h in
private lemma cross (x y : ℝ) {t : ℝ} (hl : |t| ≤ 0.005) :
    -0.005*(x^2+y^2) ≤ 2*x*y*t := by
  have g := mul_le_mul_of_nonneg_left hl (abs_nonneg (x*y))
  rw [← abs_mul] at g
  have u : 2*|x*y| ≤ x^2+y^2 := by
    rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul,abs_le]
    constructor <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x-y)]
  linarith only [g,u,neg_le_abs (x*y*t)]

lemma form (i j k : ℝ) :
    0.38*(i^2+j^2+k^2) ≤ ‖i • a+j • b+k • c‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm a b,real_inner_comm a c,real_inner_comm b c,real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linarith only [cross i j h.ab,cross i k h.ac,cross j k h.bc,
    mul_le_mul_of_nonneg_left h.aa (sq_nonneg i),
    mul_le_mul_of_nonneg_left h.bb (sq_nonneg j),
    mul_le_mul_of_nonneg_left h.cc (sq_nonneg k)]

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
    0.38*‖x‖^2 ≤ ⟪a,x⟫^2 + ⟪b,x⟫^2 + ⟪c,x⟫^2 := by
  obtain ⟨i,j,k,he⟩ := h.span x
  have u := h.form i j k
  rw [← he] at u
  have e : i*⟪a,x⟫ + j*⟪b,x⟫ + k*⟪c,x⟫ = ‖x‖^2 := by
    have he' := congrArg (fun z : E => ⟪z,x⟫) he
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at he'
    exact he'.symm
  linarith only [u,e,sq_nonneg (⟪a,x⟫-0.38*i),sq_nonneg (⟪b,x⟫-0.38*j),
    sq_nonneg (⟪c,x⟫-0.38*k)]

lemma center_bound {x : E} {L : ℝ} (hx : |⟪a,x⟫| ≤ L/2) (hy : |⟪b,x⟫| ≤ L/2)
    (hz : |⟪c,x⟫| ≤ L) : ‖x‖^2 ≤ 4*L^2 := by
  have t {v w : ℝ} (h : |v| ≤ w) : v^2 ≤ w^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h _
  linarith only [h.projections x,t hx,t hy,t hz,sq_nonneg L]
end Axes
end Mie
