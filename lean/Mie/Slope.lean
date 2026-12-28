import Mie.Imports
import Mie.Well

/-! Uniform comparison of derivatives with respect to squared lengths.
Keeping the exponent difference in the normalizing factor avoids a loss
as the two exponents coalesce. -/
noncomputable section
open Real
namespace Mie.Hcp
variable {m n z τ : ℝ}

def W (m n z : ℝ) := (n*z^(-(m/2)) - m*z^(-(n/2))) / (m-n)
def coef (m n : ℝ) := m*n/(2*(m-n))
def slopeV (m n z : ℝ) :=
  coef m n * z^(-(n/2)) * (1-z^(-((m-n)/2))) / z
def unitSlope (m n : ℝ) :=
  coef m n * (2.67:ℝ)^(-(n/2)) * (1-(2:ℝ)^(-((m-n)/2)))

lemma W_eq (m n : ℝ) {z : ℝ} (h : 0 ≤ z) : W m n z = V m n (√z) := by
  have ht (r : ℝ) : (√z)^(-r) = z^(-(r/2)) := by
    rw [sqrt_eq_rpow,← rpow_mul h]; ring_nf
  rw [W,V,ht,ht]

lemma slope_deriv (m n : ℝ) (h : 0 < z) : HasDerivAt (W m n) (slopeV m n z) z := by
  have hm := hasDerivAt_rpow_const (p := -(m/2)) (Or.inl h.ne')
  have hn := hasDerivAt_rpow_const (p := -(n/2)) (Or.inl h.ne')
  have u := ((hm.const_mul n).sub (hn.const_mul m)).div_const (m-n)
  convert! u using 1
  rw [slopeV,coef,rpow_sub_one h.ne',rpow_sub_one h.ne',
    show -(m/2) = -(n/2) + -((m-n)/2) by ring, rpow_add h]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma coef_pos (s : Steep m n) : 0 < coef m n :=
  div_pos (mul_pos s.mpos s.npos) (mul_pos (by norm_num) (sub_pos.mpr s.1))

lemma unit_pos (s : Steep m n) : 0 < unitSlope m n := by
  have ht : (2:ℝ)^(-((m-n)/2)) < 1 := by
    simpa using rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (show -((m-n)/2) < 0 by linarith [s.1])
  exact mul_pos (mul_pos (coef_pos s) (by positivity)) (sub_pos.mpr ht)

lemma third_lower (s : Steep m n) (hl : 2 ≤ z) (hu : z ≤ 2.67) :
    unitSlope m n / 3 ≤ slopeV m n z := by
  have ht := rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) hl
    (show -((m-n)/2) ≤ 0 by linarith [s.1])
  have h := rpow_le_rpow_of_nonpos (by linarith : 0 < z) hu (show -(n/2) ≤ 0 by linarith [s.npos])
  have hh : 0 ≤ 1 - (2:ℝ)^(-((m-n)/2)) := by
    have hn := unit_pos s
    exact nonneg_of_mul_nonneg_right hn.le (mul_pos (coef_pos s) (by positivity))
  apply le_trans (div_le_div_of_nonneg_left (unit_pos s).le (by linarith : 0 < z)
    (by linarith : z ≤ 3))
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (coef_pos s).le) (sub_le_sub_left ht 1)
    hh (mul_nonneg (coef_pos s).le (rpow_nonneg (by linarith) _))

private lemma compare_log (ht : 0 < τ) (hz : 2 ≤ z) :
    1-z^(-τ) ≤ 2*z*(1-(2:ℝ)^(-τ)) := by
  have h : 0 < z := by linarith
  have a : 1-z^(-τ) ≤ τ*(z-1) := by
    rw [rpow_def_of_pos h]
    linarith [add_one_le_exp (log z * -τ),mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) ht.le]
  have b : (1+τ/2) * (2:ℝ)^(-τ) ≤ 1 := by
    rw [rpow_neg (by norm_num),← div_eq_mul_inv,div_le_one (by positivity),
      rpow_def_of_pos (by norm_num)]
    have hu : 1/2 ≤ log 2 := by
      linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_right hu ht.le,add_one_le_exp (log 2 * τ)]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1+τ/2)
  linarith only [a,mul_le_mul_of_nonneg_left b h.le,ht,mul_pos ht (rpow_pos_of_pos h (-τ))]

lemma slope_pos (s : Steep m n) (hz : 2 ≤ z) : 0 ≤ slopeV m n z := by
  have h : 0 < z := by linarith
  have ht : z^(-((m-n)/2)) ≤ 1 := by
    simpa using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ z)
      (show -((m-n)/2) ≤ 0 by linarith [s.1])
  have h₁ := coef_pos s
  have h₂ := sub_nonneg.mpr ht
  unfold slopeV
  positivity

lemma slope_upper (s : Steep m n) (hz : 2.67 ≤ z) :
    slopeV m n z ≤ 2 * unitSlope m n * (2.67/z)^100 := by
  have h : 0 < z := by linarith
  have hc := coef_pos s
  have ht := compare_log (by linarith [s.1] : 0 < (m-n)/2) (by linarith : 2 ≤ z)
  have a := mul_le_mul_of_nonneg_left ht (mul_pos hc (rpow_pos_of_pos h (-(n/2)))).le
  have hd := unit_pos s
  have hpow : (2.67/z)^(n/2) ≤ (2.67/z)^100 := by
    rw [← rpow_natCast _ 100]
    exact rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one h).mpr hz)
      (by push_cast; linarith [s.2.1])
  apply le_trans _ (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * unitSlope m n))
  rw [slopeV,div_le_iff₀ h,unitSlope,div_rpow (by norm_num) h.le,
    rpow_neg (by norm_num : (0:ℝ) ≤ 2.67),div_eq_mul_inv (2.67 ^ (n/2)),← rpow_neg h.le]
  have e := rpow_pos_of_pos (by norm_num : (0:ℝ) < 2.67) (n/2)
  convert a using 1
  field_simp

end Mie.Hcp
