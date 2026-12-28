import Mie.Rates

noncomputable section
open Real
namespace Mie
open Hcp
variable {m n z r x y : ℝ}

lemma slope_bound (s : Steep m n) (hz : 1 ≤ z) :
    0 ≤ slopeV m n z ∧ slopeV m n z ≤ n^2*z^(-(n/2)) := by
  have hp : 0 < z := by linarith
  have hd := sub_pos.mpr s.1
  have hn := s.npos
  have t := rpow_pos_of_pos hp (-(n/2))
  have u := rpow_pos_of_pos hp (-((m-n)/2))
  have h : z^(-((m-n)/2)) ≤ 1 := by
    simpa using rpow_le_rpow_of_exponent_le hz (show -((m-n)/2) ≤ 0 by linarith)
  have v : 1 - z^(-((m-n)/2)) ≤ (m-n)/2*(z-1) := by
    rw [rpow_def_of_pos hp]
    linarith only [add_one_le_exp (log z * -((m-n)/2)),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hd.le]
  have w : m*(1 - z^(-((m-n)/2))) ≤ 2*n*(m-n)*z := by
    linarith only [hd,mul_le_mul_of_nonneg_left v hn.le,mul_pos hd u,
      mul_le_mul_of_nonneg_right s.2.1 hd.le,mul_pos (mul_pos hn hd) hp]
  constructor
  · exact div_nonneg (mul_nonneg (mul_pos (coef_pos s) t).le (sub_nonneg.mpr h)) hp.le
  rw [slopeV,coef, div_le_iff₀ hp,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right w (mul_pos hn t).le]

lemma slope_drop (s : Steep m n) {c : ℝ} (hr : 1 ≤ r)
    (hl : n^2*r^(-(n/2)) ≤ c) (hx : r ≤ x) (hy : r ≤ y) :
    W m n x - c*|y-x| ≤ W m n y := by
  have h (a b : ℝ) (ha : r ≤ a) (hb : a < b) :
      0 ≤ W m n b - W m n a ∧ W m n b - W m n a ≤ c*(b-a) := by
    have hp := zero_lt_one.trans_le (hr.trans ha)
    obtain ⟨z,⟨l,_⟩,hz⟩ := exists_hasDerivAt_eq_slope (W m n) (slopeV m n) hb
      (fun z ht => (slope_deriv m n (hp.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun z ht => slope_deriv m n (hp.trans ht.1))
    have hu := slope_bound s ((hr.trans ha).trans l.le)
    have hv := rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hr) (ha.trans l.le)
      (by linarith [s.npos] : -(n/2) ≤ 0)
    rw [← (eq_div_iff (sub_pos.mpr hb).ne').mp hz]
    exact ⟨mul_nonneg hu.1 (sub_pos.mpr hb).le, mul_le_mul_of_nonneg_right
      (hu.2.trans ((mul_le_mul_of_nonneg_left hv (sq_nonneg n)).trans hl)) (sub_pos.mpr hb).le⟩
  have hc : 0 ≤ c := (mul_nonneg (sq_nonneg _) (rpow_pos_of_pos (zero_lt_one.trans_le hr) _).le).trans hl
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · linarith [(h _ _ hx hxy).1,mul_nonneg hc (abs_nonneg (y-x))]
  · simp [hxy]
  · rw [abs_of_neg (sub_neg.mpr hxy)]; linarith [(h _ _ hy hxy).2]

lemma lipschitz_high (s : Steep m n) : n^2*(2.64:ℝ)^(-(n/2)) ≤ 0.000001*lip n := by
  have h : (1.999/2.64:ℝ)^(n/2) ≤ 0.000001 := by
    apply le_trans (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show ((100:ℕ):ℝ) ≤ n/2 by push_cast; linarith [s.2.1]))
    rw [rpow_natCast]; norm_num
  rw [ratio (by norm_num : (0:ℝ)<2.64) (by norm_num : (0:ℝ)<1.999) n,lip]
  linarith only [mul_le_mul_of_nonneg_right h
    (mul_nonneg (sq_nonneg n) (rpow_pos_of_pos (by norm_num : (0:ℝ)<1.999) (-(n/2))).le)]
end Mie
