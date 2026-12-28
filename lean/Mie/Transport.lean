import Mie.Steps

noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E Rotation)
open Ground.Star Finset
namespace Mie.Star
set_option maxHeartbeats 950000

variable {F : Finset E} {p : E} {x : Shape} {ε : ℝ}

private lemma step_dot (i j : I) (h : D true i j = 9) :
    ⟪step 0 i,step 0 j⟫ = 1/2 := by
  obtain ⟨U,hU⟩ := canonical
  have ht := std_sq true i j
  rw [h,← U.isometry.dist_eq, hU,hU,dist_eq_norm_sub,norm_sub_sq_real,step_unit,step_unit] at ht
  norm_num at ht
  linarith

lemma tetra_frame (i j k : I) (a : D true i j = 9) (b : D true i k = 9) (c : D true j k = 9) : ∃ Q : Rotation, ∀ r s t : ℝ,
    Q (Ground.vec r s t) =
      r • step 0 i + s • step 0 j + t • step 0 k := by
  have hu (j : I) : ⟪step 0 j,step 0 j⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,step_unit,one_pow]
  exact makeFrame (hu i) (hu _) (hu _) (step_dot _ _ a) (step_dot _ _ c) (step_dot _ _ b)

private lemma bound_coef (r s t : ℝ) :
    |r| + |s| + |t| ≤ 3*‖Ground.vec r s t‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,vec_sq]
  linarith only [sq_nonneg (|r|-|s|),sq_nonneg (|s|-|t|),sq_nonneg (|t|-|r|),
    sq_abs r,sq_abs s,sq_abs t,sq_nonneg (r+s+t),sq_nonneg r,sq_nonneg s,sq_nonneg t]

private lemma stretch_lower (hx : SmallShape x) (y : E) :
    0.999 * ‖y‖ ≤ ‖stretchMap x y‖ := by
  have h := norm_sub_norm_le y (stretchMap x y)
  rw [← dist_eq_norm_sub,dist_comm] at h
  linarith only [h,stretch_near hx y]

lemma stretch_onto (hx : SmallShape x) : Function.Surjective (stretchMap x) := by
  apply LinearMap.injective_iff_surjective.mp
  intro y z he
  have u := stretch_lower hx (y-z)
  rw [map_sub,he,sub_self,norm_zero] at u
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

lemma tetra_coords (hx : SmallShape x) (i j k : I) (a : D true i j = 9) (b : D true i k = 9) (c : D true j k = 9) (y : E) :
    ∃ r s t : ℝ, y = r • step x i + s • step x j + t • step x k ∧
      |r|+|s|+|t| ≤ 3.1*‖y‖ := by
  obtain ⟨Q,hQ⟩ := tetra_frame i j k a b c
  obtain ⟨z,rfl⟩ := stretch_onto hx y
  obtain ⟨v,rfl⟩ := Q.surjective z
  obtain ⟨r,s,t,rfl⟩ := vec_surj v
  refine ⟨r,s,t,by rw [hQ,map_add,map_add,map_smul,map_smul,map_smul,
    stretch_step,stretch_step,stretch_step],?_⟩
  have h := stretch_lower hx (Q (Ground.vec r s t))
  rw [Q.norm_map] at h
  linarith only [h,bound_coef r s t,norm_nonneg (Ground.vec r s t)]

lemma rotation_bound (hx : SmallShape x) (i j k : I) (a : D true i j = 9) (b : D true i k = 9) (c : D true j k = 9) {Q T : Rotation}
    (hi : dist (Q (step x i)) (T (step x i)) ≤ 3*ε)
    (hj : dist (Q (step x j)) (T (step x j)) ≤ 3*ε)
    (hk : dist (Q (step x k)) (T (step x k)) ≤ 3*ε)
    (y : E) : dist (Q y) (T y) ≤ 10*ε*‖y‖ := by
  have h : 0 ≤ ε := by linarith [dist_nonneg.trans hi]
  obtain ⟨r,s,t,e,hl⟩ := tetra_coords hx i j k a b c y
  have hh : dist (Q y) (T y) ≤ (|r|+|s|+|t|)*(3*ε) := by
    rw [e,map_add,map_add,map_add,map_add,add_mul,add_mul]
    apply (dist_add_add_le _ _ _ _).trans
    refine add_le_add ((dist_add_add_le _ _ _ _).trans (add_le_add ?_ ?_)) ?_
    all_goals rw [map_smul,map_smul,dist_smul₀,Real.norm_eq_abs]
    · exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
  linarith only [hh,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 3*ε),
    mul_nonneg h (norm_nonneg y)]

namespace Hex

def Aligned (f : Hex F p) (x : Shape) (Q : Rotation) (ε : ℝ) :=
  ∀ i, dist (f.v i) (p+Q (step x i)) ≤ ε

variable {f : Hex F p} {i : I} {g : Hex F (f.v i)} {Q T : Rotation}

lemma ideal (f : Hex F p) {m n : ℝ} (H : Ground.L12) (s : Steep m n)
    (hp : p ∈ F) (hd : Deep n F p 5) (ht : 0 ≤ ε ∧ ε ≤ 0.000001)
    (hl : LocalError ε F p) : ∃ Q, f.Aligned 0 Q (113*ε) := by
  obtain ⟨U,hU⟩ := canonical
  obtain ⟨Q,hQ⟩ := hd.fit H s hp f.toFan ht hl
  rw [f.hex] at hQ
  refine ⟨U.symm.trans Q,fun i => ?_⟩
  simpa only [← hU,LinearIsometryEquiv.trans_apply,U.symm_apply_apply] using hQ i

lemma Joins.frames (j : f.Joins i g) (hx : SmallShape x)
    (hf : f.Aligned x Q ε) (hg : g.Aligned x T ε) (y : E) :
    dist (switchFrame i Q y) (T y) ≤ 10*ε*‖y‖ := by
  obtain ⟨a,b,c⟩ := j
  obtain ⟨l,u,v⟩ := step_join x i
  have hε := dist_nonneg.trans (hf i)
  have h (k : I) : dist (f.v i + Q (step x k - step x i)) (f.v k) ≤ 2*ε := by
    have e : dist (f.v i + Q (step x k - step x i)) (p+Q (step x k)) =
        dist (f.v i) (p+Q (step x i)) := by
      rw [map_sub,dist_eq_norm_sub,dist_eq_norm_sub,
        show f.v i + (Q (step x k)-Q (step x i)) - (p+Q (step x k)) =
          f.v i - (p+Q (step x i)) by abel]
    linarith only [e,hf i,hf k,dist_triangle_right (f.v i+Q (step x k-step x i))
      (f.v k) (p+Q (step x k))]
  have tr : ∀ z, D true (back z) (leftNew z) = 9 ∧ D true (back z) (rightNew z) = 9 ∧
      D true (leftNew z) (rightNew z) = 9 := by decide +kernel
  obtain ⟨ta,tb,tc⟩ := tr i
  apply rotation_bound hx _ _ _ ta tb tc
  · rw [switch_apply,l,map_neg,← dist_add_left (f.v i)]
    have ha := hg (back i)
    rw [a] at ha
    have e : dist (f.v i + -Q (step x i)) p = dist (f.v i) (p+Q (step x i)) := by
      rw [dist_eq_norm_sub,dist_eq_norm_sub,
        show f.v i + -Q (step x i) - p = f.v i - (p+Q (step x i)) by abel]
    apply (dist_triangle _ p _).trans
    linarith only [ha,e,hf i,hε]
  · rw [switch_apply,u,← dist_add_left (f.v i)]
    have hb := hg (leftNew i)
    rw [b] at hb
    apply (dist_triangle _ (f.v (leftStep i)) _).trans
    linarith only [hb,h (leftStep i)]
  · rw [switch_apply,v,← dist_add_left (f.v i)]
    have hc := hg (rightNew i)
    rw [c] at hc
    apply (dist_triangle _ (f.v (rightStep i)) _).trans
    linarith only [hc,h (rightStep i)]

end Hex
end Mie.Star
