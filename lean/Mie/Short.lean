import Mie.Well
noncomputable section
open Real
namespace Mie
variable {m n r : ℝ}

private lemma power_floor (hr : 0 < r) (h : r ≤ 0.99) {t : ℝ} {k : ℕ}
    (hk : (k:ℝ) ≤ t) {c : ℝ} (hc : 0 ≤ c) (test : c*0.99^k ≤ 1) :
    c ≤ r^(-t) := by
  apply le_trans _ (rpow_le_rpow_of_exponent_ge hr (by linarith)
    (show -t ≤ -(k:ℝ) by linarith))
  rw [rpow_neg hr.le,rpow_natCast,← one_div, le_div_iff₀ (pow_pos hr _)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h _) hc).trans test

/-- A stronger deletion threshold gives enough slack in the annulus
inequality to handle roots with more than twelve short edges. -/
lemma short_repulsion (s : Steep m n) (hr : 0 < r) (h : r ≤ 0.99) :
    38 ≤ V m n r * r^3 := by
  have hl : log r ≤ -0.01 := by linarith [log_le_sub_one_of_pos hr]
  have u : 7.4 ≤ r^(-n) := power_floor hr h (k := 200) (by push_cast; exact s.2.1)
    (by norm_num) (by norm_num)
  have hu : 7.2 ≤ r^(-n) * r^3 := by
    rw [← rpow_natCast r 3,← rpow_add hr,show -n+((3:ℕ):ℝ) = -(n-3) by push_cast; ring]
    exact power_floor hr h (k := 197) (by push_cast; linarith [s.2.1]) (by norm_num) (by norm_num)
  suffices hV : 5.4 * r^(-n) ≤ V m n r by
    linarith only [hu,mul_le_mul_of_nonneg_right hV (pow_pos hr 3).le]
  rcases s.2.2 with hd|hn
  · have h₁ : 1 ≤ n * (-log r) := by
      linarith [s.2.1,mul_le_mul_of_nonneg_left hl s.npos.le]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hd)
    have h₃ := add_one_le_exp ((2*n-m)*log r)
    have h₄ : m-n ≤ n*exp ((2*n-m)*log r) := by
      linarith only [h₂,mul_le_mul_of_nonneg_left h₃ s.npos.le]
    have e : exp ((2*n-m)*log r) * r^(-n) * r^(-n) = r^(-m) := by
      rw [rpow_def_of_pos hr,rpow_def_of_pos hr,← exp_add,← exp_add]
      ring_nf
    have h₅ := mul_le_mul_of_nonneg_right h₄ (pow_pos (rpow_pos_of_pos hr (-n)) 2).le
    rw [mul_assoc n,pow_two,← mul_assoc (exp _),e] at h₅
    have h₆ := mul_le_mul_of_nonneg_right u
      (mul_nonneg (sub_nonneg.mpr s.1.le) (rpow_pos_of_pos hr (-n)).le)
    rw [V,le_div_iff₀ (sub_pos.mpr s.1)]
    linarith only [h₅,h₆,mul_nonneg (sub_nonneg.mpr hd) (rpow_pos_of_pos hr (-n)).le]
  · apply le_trans _ (tangent s hr)
    apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos hr _).le
    linarith [mul_le_mul_of_nonneg_left hl s.npos.le]
end Mie
