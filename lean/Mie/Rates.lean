import Mie.Slope

noncomputable section
open Real
namespace Mie

/-- Scale of the HCP return over two layers. -/
def gain (n : ℝ) := (8/3:ℝ)^(-(n/2))
def lip (n : ℝ) := n^2 * (1.999:ℝ)^(-(n/2))

lemma gain_pos (n : ℝ) : 0 < gain n := by unfold gain; positivity
lemma lip_nn (n : ℝ) : 0 ≤ lip n := by unfold lip; positivity
variable {m n b r : ℝ}

lemma decay4 (s : Steep m n) (hb : 0 < b) (h : b ≤ 0.9) :
    n^4 * b^(n/2) ≤ 200^4*b^100 := by
  have hn := s.2.1
  have he : n ≤ 200 * exp ((n-200)/200) := by
    linarith [add_one_le_exp ((n-200)/200)]
  have hu : log b ≤ -0.1 := by linarith [log_le_sub_one_of_pos hb]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.npos.le he 4)
    (rpow_pos_of_pos hb (n/2)).le)
  rw [mul_pow,mul_assoc,← exp_natCast_mul,← rpow_natCast b 100,rpow_def_of_pos hb,rpow_def_of_pos hb,
    ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  push_cast
  linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ n-200 by linarith)]

lemma decay1 (s : Steep m n) (hb : 0 < b) (h : b ≤ 0.9) :
    n * b^(n/2) ≤ 200*b^100 := by
  have u := decay4 s hb h
  have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) s.2.1 3)
    (mul_nonneg s.npos.le (rpow_pos_of_pos hb (n/2)).le)
  linarith only [t,u]

lemma ratio {c : ℝ} (hr : 0 < r) (hc : 0 < c) (n : ℝ) :
    r^(-(n/2)) = (c/r)^(n/2) * c^(-(n/2)) := by
  rw [div_rpow hc.le hr.le,rpow_neg hc.le,rpow_neg hr.le]
  have h := rpow_pos_of_pos hr (n/2)
  have k := rpow_pos_of_pos hc (n/2)
  field_simp

lemma lip_sq (s : Steep m n) : lip n ^ 2 ≤ 5e-9*gain n := by
  have h : ((1.999:ℝ)^(-(n/2)))^2 = (1.999^2:ℝ)^(-(n/2)) := by
    rw [sq,sq (1.999:ℝ),mul_rpow (by norm_num) (by norm_num)]
  have u : n^4 * ((8/3:ℝ)/1.999^2)^(n/2) ≤ 5e-9 :=
    (decay4 s (by norm_num) (by norm_num)).trans (by norm_num)
  rw [lip,mul_pow,h,← pow_mul,show 2*2 = (4:ℕ) from rfl,ratio (c := 8/3) (by norm_num)
    (by norm_num) n,← mul_assoc]
  exact mul_le_mul_of_nonneg_right u (gain_pos _).le

lemma scale_comparison (s : Steep m n) {c : ℝ} (hr : 0 < r)
    (h : (8/3)/r ≤ 0.9) (hc : 200*((8/3)/r)^100 ≤ c) :
    n*r^(-(n/2)) ≤ c*gain n := by
  rw [ratio hr (by norm_num : (0:ℝ)<8/3) n,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((decay1 s (by positivity) h).trans hc) (gain_pos _).le

lemma attractive_lower (s : Steep m n) (hr : 1 ≤ r) :
    -n*r*r^(-n) ≤ V m n r := by
  apply le_trans _ (tangent s (by linarith))
  apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos (by linarith) _).le
  linarith [s.2.1,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by linarith : 0 < r)) s.npos.le]

lemma three_lower (s : Steep m n) : -0.0016*gain n ≤ Hcp.W m n 3 := by
  have e : (√3)^(-n) = (3:ℝ)^(-(n/2)) := by
    rw [sqrt_eq_rpow,← rpow_mul (by norm_num : (0:ℝ) ≤ 3)]; ring_nf
  have h : log (√3) ≤ 0.8 := by
    linarith [log_le_sub_one_of_pos (by positivity : 0 < √3),
      show √3 ≤ 1.8 by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]]
  rw [Hcp.W_eq m n (by norm_num)]
  apply le_trans _ (tangent s (by positivity))
  rw [e]
  have u := scale_comparison s (r := 3) (c := 0.0016) (by norm_num) (by norm_num) (by norm_num)
  have v : 1+n*log (√3) ≤ n := by linarith [s.2.1,mul_le_mul_of_nonneg_left h s.npos.le]
  linarith only [u,mul_le_mul_of_nonneg_right v (rpow_pos_of_pos (by norm_num : (0:ℝ)<3) (-(n/2))).le]

lemma return_upper (s : Steep m n) : Hcp.W m n (8/3) ≤ -gain n := by
  have h : (1:ℝ) ≤ √(8/3) := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 8/3),sqrt_nonneg (8/3)]
  rw [Hcp.W_eq m n (by norm_num),gain]
  apply le_trans (attraction s h)
  rw [sqrt_eq_rpow,← rpow_mul (by norm_num : (0:ℝ) ≤ 8/3),
    show (1/2:ℝ) * -n = -(n/2) by ring]
end Mie
