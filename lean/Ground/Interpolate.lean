import Ground.Sectors

noncomputable section
open Real
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1600000

lemma arc_upper {a b t l r U : ℝ} (h : a^2 + b^2 ≤ 1) (hl : l ≤ t) (hr : t ≤ r)
    (gl : a * cos l + b * sin l ≤ U) (gr : a * cos r + b * sin r ≤ U) :
    a * cos t + b * sin t ≤ U + (r-l)^2/8 := by
  let m := (l+r)/2
  let f (x : ℝ) := a*cos x + b*sin x + (x-m)^2/2
  let g (x : ℝ) := a*(-sin x) + b*cos x + (x-m)
  let k (x : ℝ) := a*(-cos x) + b*(-sin x) + 1
  have d (x) : HasDerivAt f (g x) x := by
    unfold f g
    convert (((hasDerivAt_cos x).const_mul a).add ((hasDerivAt_sin x).const_mul b)).add
      ((((hasDerivAt_id' x).sub_const m).pow 2).div_const 2) using 1
    <;> ring
  have e (x) : HasDerivAt g (k x) x := by
    exact ((((hasDerivAt_sin x).neg).const_mul a).add ((hasDerivAt_cos x).const_mul b)).add
      ((hasDerivAt_id' x).sub_const m)
  have u : ConvexOn ℝ Set.univ f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).hasDerivWithinAt) (fun x _ => (e x).hasDerivWithinAt)
    intro x _
    unfold k
    linarith [sq_nonneg (a-cos x),sq_nonneg (b-sin x),cos_sq_add_sin_sq x]
  have z := u.le_max_of_mem_Icc (Set.mem_univ l) (Set.mem_univ r)
    (show t ∈ Set.Icc l r from ⟨hl,hr⟩)
  have g' : f t ≤ U+(r-l)^2/8 := by
    apply z.trans
    apply max_le <;> unfold f m <;> linarith
  unfold f at g'
  linarith [sq_nonneg (t-m)]

def fee (w : ℝ) := 0.00000004*w^2

lemma arc_bound {a b t l r L U : ℝ} (h : a^2 + b^2 ≤ 1) (hl : l ≤ t) (hr : t ≤ r)
    (g : ∀ x, x=l ∨ x=r → L ≤ a * C x + b * S x ∧ a * C x + b * S x ≤ U) :
    L - fee (r-l) ≤ a*C t+b*S t ∧ a*C t+b*S t ≤ U+fee (r-l) := by
  have f : (rad r-rad l)^2/8 ≤ fee (r-l) := by
    have m : π^2 ≤ 3.15^2 := by nlinarith [pi_lt_d2,pi_pos]
    rw [← rad_sub]
    unfold fee rad
    linarith [mul_le_mul_of_nonneg_right m (sq_nonneg (r-l)),sq_nonneg (r-l)]
  have l' := g _ (Or.inl rfl)
  have r' := g _ (Or.inr rfl)
  refine ⟨?_, (arc_upper h (rad_le.mpr hl) (rad_le.mpr hr) l'.2 r'.2).trans
    (add_le_add_right f _)⟩
  unfold C S at *
  have z := arc_upper (a := -a) (b := -b) (U := -L) (by nlinarith)
    (rad_le.mpr hl) (rad_le.mpr hr) (by linarith) (by linarith)
  linarith

lemma coef (x d : ℝ) : C x^2+(S x*C d)^2 ≤ 1 := by
  unfold C S
  rw [mul_pow]
  nlinarith [cos_sq_add_sin_sq (rad x),cos_sq_add_sin_sq (rad d),
    mul_nonneg (sq_nonneg (sin (rad x))) (sq_nonneg (sin (rad d)))]

lemma sph_bound {a b x y w h d L U : ℝ} (la : x ≤ a) (ra : a ≤ x+w)
    (lb : y ≤ b) (rb : b ≤ y+h)
    (g : ∀ i, i=x ∨ i=x+w → ∀ j, j=y ∨ j=y+h → L ≤ sph i j d ∧ sph i j d ≤ U) :
    L-fee w-fee h ≤ sph a b d ∧ sph a b d ≤ U+fee w+fee h := by
  have f (j) (hj : j=y ∨ j=y+h) :
      L-fee w ≤ C a*C j+S a*S j*C d ∧ C a*C j+S a*S j*C d ≤ U+fee w := by
    have m := arc_bound (L := L) (U := U) (coef j d) la ra (by
      intro i hi
      have t := g i hi j hj
      unfold sph at t
      constructor <;> linarith)
    rw [add_sub_cancel_left] at m
    constructor <;> linarith
  have m := arc_bound (L := L-fee w) (U := U+fee w) (coef a d) lb rb (by
    intro j hj; constructor <;> linarith [f j hj])
  rw [add_sub_cancel_left] at m
  unfold sph
  constructor <;> linarith

lemma sph_range (a b d : ℝ) : -1 ≤ sph a b d ∧ sph a b d ≤ 1 := by
  have e : C a^2+S a^2=1 := cos_sq_add_sin_sq _
  unfold sph
  constructor
  · linarith [coef b d,sq_nonneg (C a+C b),sq_nonneg (S a+S b*C d)]
  · linarith [coef b d,sq_nonneg (C a-C b),sq_nonneg (S a-S b*C d)]

lemma spos {x : ℝ} (a : 0 ≤ x) (b : x ≤ 18000) : 0 ≤ S x :=
  sin_nonneg_of_nonneg_of_le_pi (by simpa using rad_le.mpr a) (by simpa using rad_le.mpr b)
end Ground.Star
