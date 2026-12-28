import Mie.RelaxedCell
import Mie.Variation

/-! One-sided control suffices for the tangent remainder. Multiplying
the slope by z^(n/2+1) gives a monotone factor, also when m-n is small. -/
noncomputable section
open scoped Classical
open Ground (E)
open Real
namespace Mie
open Hcp
set_option maxHeartbeats 950000

variable {m n x y r : ℝ}

lemma slope_compare (s : Steep m n) (hx : 1 ≤ x) (hy : x ≤ y) :
    slopeV m n x * (1-n*(y-x)) ≤ slopeV m n y := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have k := h.trans_le hy
  have hn := s.npos
  have hb : y/x ≤ y-x+1 := by
    rw [div_le_iff₀ h]; nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hx)]
  have hpow : 1-n*(y-x) ≤ (y/x)^(-(n/2)-1) := by
    have hl : log (y/x) ≤ y-x := by linarith [log_le_sub_one_of_pos (by positivity : 0 < y/x)]
    rw [rpow_def_of_pos (by positivity)]
    linarith only [add_one_le_exp (log (y/x)*(-(n/2)-1)),
      mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ n/2+1),
      mul_le_mul_of_nonneg_right (by linarith [s.2.1] : n/2+1 ≤ n) (sub_nonneg.mpr hy)]
  apply le_trans (mul_le_mul_of_nonneg_left hpow (slope_bound s hx).1)
  have hp : x^(-(n/2)) / x * (y/x)^(-(n/2)-1) = y^(-(n/2))/y := by
    rw [← rpow_sub_one h.ne',← rpow_sub_one k.ne',← mul_rpow h.le (div_nonneg k.le h.le),
      mul_div_cancel₀ y h.ne']
  have d := rpow_le_rpow_of_nonpos h hy (by linarith [s.1] : -((m-n)/2) ≤ 0)
  have hb' := mul_le_mul_of_nonneg_left (sub_le_sub_left d 1)
    (mul_nonneg (coef_pos s).le (div_nonneg (rpow_pos_of_pos k (-(n/2))).le k.le))
  conv_lhs at hb' => rw [← hp]
  unfold slopeV
  convert hb' using 1 <;> ring

lemma slope_lower_lip (s : Steep m n) (hr : 1 ≤ r) (hx : r ≤ x) (hy : x ≤ y) :
    slopeV m n x - n*(n^2*r^(-(n/2)))*(y-x) ≤ slopeV m n y := by
  have hd := s.npos
  have h := rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hr) hx (by linarith : -(n/2) ≤ 0)
  have b := (slope_bound s (hr.trans hx)).2.trans (mul_le_mul_of_nonneg_left h (sq_nonneg n))
  linarith only [slope_compare s (hr.trans hx) hy,
    mul_le_mul_of_nonneg_right b (mul_nonneg hd.le (sub_nonneg.mpr hy))]

theorem tangent_lower (s : Steep m n) (hr : 1 ≤ r) (hx : r ≤ x) (hy : r ≤ y) :
    W m n x + slopeV m n x*(y-x) - n*(n^2*r^(-(n/2)))*(y-x)^2 ≤ W m n y := by
  let K := n*(n^2*r^(-(n/2)))
  have hK : 0 ≤ K := by
    have hn := s.npos
    have hu := zero_lt_one.trans_le hr
    unfold K; positivity
  have mean (a b : ℝ) (ha : r ≤ a) (hab : a < b) :
      ∃ z, a < z ∧ z < b ∧ W m n b - W m n a = slopeV m n z*(b-a) := by
    have h := zero_lt_one.trans_le (hr.trans ha)
    obtain ⟨z,⟨l,u⟩,hz⟩ := exists_hasDerivAt_eq_slope (W m n) (slopeV m n) hab
      (fun z ht => (slope_deriv m n (h.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun z ht => slope_deriv m n (h.trans ht.1))
    exact ⟨z,l,u,((eq_div_iff (sub_pos.mpr hab).ne').mp hz).symm⟩
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨z,l,u,he⟩ := mean x y hx h
    have ht : slopeV m n x - K*(y-x) ≤ slopeV m n z :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (show z-x ≤ y-x by linarith) hK) _).trans
        (slope_lower_lip s hr hx l.le)
    unfold K at ht
    linarith only [he,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h.le)]
  · simp [h]
  · obtain ⟨z,l,u,he⟩ := mean y x hy h
    have ht : slopeV m n z - K*(x-y) ≤ slopeV m n x :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (show x-z ≤ x-y by linarith) hK) _).trans
        (slope_lower_lip s hr (hy.trans l.le) u.le)
    unfold K at ht
    linarith only [he,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h.le)]

lemma second_small (s : Steep m n) : n*lip n ≤ 1e-22 := by
  have d := decay4 s (by norm_num : (0:ℝ) < 1/1.999) (by norm_num)
  rw [one_div,inv_rpow (by norm_num),← rpow_neg (by norm_num)] at d
  have u := mul_le_mul_of_nonneg_right s.2.1
    (mul_nonneg (pow_nonneg s.npos.le 3)
      (rpow_pos_of_pos (by norm_num : (0:ℝ)<1.999) (-(n/2))).le)
  unfold lip
  linarith only [d,u]

lemma second_cost (s : Steep m n) (hx : 1.999 ≤ x) :
    24*slopeV m n x + 147*(n*lip n) ≤ 1.48e-20 := by
  have h := (slope_bound s (by linarith : 1 ≤ x)).2
  have u : slopeV m n x ≤ lip n := h.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith [s.npos] : -(n/2) ≤ 0)) (sq_nonneg n))
  linarith only [u,second_small s,mul_le_mul_of_nonneg_right s.2.1 (lip_nn n)]

variable {a b c : Axis} {Z σ : ℝ}
theorem Axis.second_shell (s : Steep m n) (ha : Axes a.v b.v c.v) (ab : Axis.Balanced a b Z σ)
    (bc : Axis.Balanced b c Z σ) (ca : Axis.Balanced c a Z σ) (hs : σ ≤ 0.00001)
    (hz : 1.9998 ≤ Z) :
    3*W m n Z + slopeV m n Z/2*(Axis.four a b + Axis.four b c + Axis.four c a - 6*Z)
      - 1.48e-20*σ^2 ≤ V m n (dist a.plus a.minus) + V m n (dist b.plus b.minus)
        + V m n (dist c.plus c.minus) := by
  have h₁ : 1.999 ≤ Z := by linarith
  have t := Axis.transfer ha ab bc ca hs (slope_bound s (by linarith : 1 ≤ Z)).1
    (mul_nonneg s.npos.le (lip_nn n)) (W m n) (fun r hr =>
      tangent_lower s (by norm_num) h₁ (by linarith [(abs_le.mp hr).1]))
  have w (p q : E) : W m n (dist p q^2) = V m n (dist p q) := by
    rw [W_eq m n (sq_nonneg _),sqrt_sq dist_nonneg]
  rw [w,w,w] at t
  linarith only [t,mul_le_mul_of_nonneg_right (second_cost s h₁) (sq_nonneg σ)]
end Mie
