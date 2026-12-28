import Mie.RelaxedMetric
import Mie.Shape

/-! Pull a small prescribed axial change out of the observed vectors,
apply the unit-star fit to the corrected vectors, and put the axial
change back in the new frame. -/
noncomputable section
open scoped RealInnerProductSpace
open Ground (E Rotation)
open Ground.Star
namespace Mie.Star
set_option maxHeartbeats 1200000
variable {x : Shape} {t σ ε : ℝ}

private lemma dist_perturb {a b c d : E} (h : dist a c ≤ t) (g : dist b d ≤ t) :
    |dist a b-dist c d| ≤ 2*t := by
  rw [abs_le]
  constructor <;> linarith only [h,g,dist_triangle a c b,dist_triangle_right c b d,
    dist_triangle_left c d a,dist_triangle a b d,dist_comm a c]

private lemma ideal_pair (i j : I) : dist (step 0 i) (step 0 j)^2 = D true i j/(9:ℝ) := by
  obtain ⟨U,hU⟩ := canonical
  rw [← hU,← hU,U.isometry.dist_eq,std_sq]

lemma refit {w : I → E} (Q : Rotation)
    (ht : 0 ≤ t ∧ 3*t ≤ 0.000001)
    (ha : ∀ i, dist (w i) (Q (step 0 i)) ≤ 0.001)
    (hr : ∀ i, |‖w i‖^2-1| ≤ t)
    (hd : ∀ i j, D true i j = 9 ∨ D true i j = 18 →
      |dist (w i) (w j)^2 - dist (step 0 i) (step 0 j)^2| ≤ t) :
    ∃ T : Rotation, ∀ i, dist (w i) (T (step 0 i)) ≤ 337*t := by
  let v (i) := direction 0 (w i)
  have rad (i) : |‖w i‖-1| ≤ t := by
    have h := hr i
    rw [show ‖w i‖^2-1 = (‖w i‖+1)*(‖w i‖-1) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖w i‖+1)] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) (by simp)).trans h
  have pos (i) : 0 < ‖w i‖ := by linarith [(abs_le.mp (rad i)).1,ht.2]
  have unit (i) : ‖v i‖ = 1 := dir_unit (by simpa using pos i)
  have hv (i) : dist (w i) (v i) ≤ t := by
    have he : w i = ‖w i‖ • v i := by
      simp only [v,direction,sub_zero,smul_smul,mul_inv_cancel₀ (pos i).ne',one_smul]
    rw [dist_eq_norm_sub,he,show ‖w i‖ • v i-v i = (‖w i‖-1) • v i by rw [sub_smul,one_smul],norm_smul,unit,Real.norm_eq_abs,mul_one]
    exact rad i
  have estimate (i j) (e : D true i j = 9 ∨ D true i j = 18) :
      |2-2*⟪v i,v j⟫-D true i j/(9:ℝ)| ≤ 10*t := by
    have a := hd i j e
    rw [ideal_pair] at a
    have h : dist (w i) (w j) + dist (v i) (v j) ≤ 4.1 := by
      have b := dist_le_norm_add_norm (w i) (w j)
      have c := dist_le_norm_add_norm (v i) (v j)
      rw [unit,unit] at c
      linarith only [b,c,(abs_le.mp (rad i)).2,(abs_le.mp (rad j)).2,ht.2]
    have u := mul_le_mul (dist_perturb (hv i) (hv j)) h (by positivity)
      (by linarith [ht.1] : 0 ≤ 2*t)
    rw [← abs_of_nonneg (by positivity : 0 ≤ dist (w i) (w j)+dist (v i) (v j)),← abs_mul,
      mul_comm (dist (w i) (w j)-dist (v i) (v j)),← sq_sub_sq] at u
    have eq : dist (v i) (v j)^2 = 2-2*⟪v i,v j⟫ := by
      rw [dist_eq_norm_sub,norm_sub_sq_real,unit,unit]; ring
    rw [← eq,abs_le]
    constructor <;> linarith only [abs_le.mp u,abs_le.mp a,ht.1]
  have g : Gram true v (3*t) := by
    refine ⟨by linarith [ht.1],ht.2,fun i => by rw [real_inner_self_eq_norm_sq,unit,one_pow],
      ?_,?_,?_⟩
    · intro i j h
      have a := estimate i j (.inl h)
      rw [h,Nat.cast_ofNat] at a
      rw [abs_le]; constructor <;> linarith only [abs_le.mp a,ht.1]
    · intro i j h
      have a := estimate i j (.inr h)
      rw [h,Nat.cast_ofNat] at a
      rw [abs_le]; constructor <;> linarith only [abs_le.mp a,ht.1]
    · intro i j h
      have hl : (18:ℝ) ≤ D true i j := by
        have := (dist_codes true i j).2
        exact_mod_cast (show 18 ≤ D true i j by omega)
      have hh : 1.41 ≤ dist (step 0 i) (step 0 j) := by
        nlinarith [ideal_pair i j,dist_nonneg (x := step 0 i) (y := step 0 j)]
      have b := dist_perturb (ha i) (ha j)
      rw [Q.isometry.dist_eq] at b
      have c := pow_le_pow_left₀ (by norm_num) (show 1.4 ≤ dist (v i) (v j) by
        linarith only [hh,abs_le.mp b,abs_le.mp (dist_perturb (hv i) (hv j)),ht.2]) 2
      rw [dist_eq_norm_sub,norm_sub_sq_real,unit,unit] at c
      linarith only [c]
  obtain ⟨U,hU⟩ := canonical
  obtain ⟨T,hT⟩ := g.position
  refine ⟨U.symm.trans T,fun i => ?_⟩
  rw [← hU,LinearIsometryEquiv.trans_apply,U.symm_apply_apply]
  linarith only [dist_triangle (w i) (v i) (T (std true i)),hv i,hT i]

/-- Polarization makes the loss a product of the shape change
and the current fit error. -/
lemma correction {y u v : E} {L r d : ℝ} (h : |‖y‖^2-‖u‖^2| ≤ L)
    (he : dist y u ≤ r) (hd : dist u v ≤ d) :
    |‖y-u+v‖^2-‖v‖^2| ≤ L+2*r*d := by
  have id : ‖y-u+v‖^2-‖v‖^2 = ‖y‖^2-‖u‖^2 - 2*⟪y-u,u-v⟫ := by
    simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_sub_left,
      inner_sub_right,real_inner_comm y u,real_inner_comm y v,real_inner_comm u v]
    ring
  have hb := abs_real_inner_le_norm (y-u) (u-v)
  rw [← dist_eq_norm_sub,← dist_eq_norm_sub] at hb
  have hu := hb.trans (mul_le_mul he hd dist_nonneg (dist_nonneg.trans he))
  rw [id,abs_le]; constructor <;> linarith only [abs_le.mp h,abs_le.mp hu]

def NearShape (x : Shape) := ∀ i, dist (step x i) (step 0 i) ≤ 0.00011

lemma box_near {A Q : ℝ} (h : Hcp.nearBox A Q) : NearShape (Hcp.shape A Q) := by
  let x := Hcp.shape A Q
  have ha : |a x-1| ≤ 0.00011 ∧ |b x-1| ≤ 0.00011 := by
    obtain ⟨a₁,b₁⟩ := Hcp.shape_sq h
    obtain ⟨_,_,_,_⟩ := h
    unfold x
    rw [abs_le,abs_le]
    have h₁ := a_pos (Hcp.shape A Q)
    have h₂ := b_pos (Hcp.shape A Q)
    constructor <;> constructor <;> nlinarith
  have aux {s : ℝ} (hs : |s-1| ≤ 0.00011) (t : ℝ) :
      (s*t-t)^2 ≤ 0.00011^2*t^2 := by
    rw [← sub_one_mul,mul_pow,← sq_abs (s-1)]
    gcongr
  have ne (y : E) : dist (stretchMap x y) y ≤ 0.00011*‖y‖ := by
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [dist_eq_norm_sub,mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    fin_cases i <;> simp [stretchMap]
    · exact aux ha.1 (y 0)
    · exact aux ha.1 (y 1)
    · exact aux ha.2 (y 2)
  intro i
  simpa only [stretch_step,step_unit,mul_one] using ne (step 0 i)
end Mie.Star
