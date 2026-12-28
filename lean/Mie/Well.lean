import Mie.Period

noncomputable section
open Ground Real
namespace Mie
variable {m n r : ℝ}

lemma V_one (s : Steep m n) : V m n 1 = -1 := by
  rw [V,div_eq_iff (sub_pos.mpr s.1).ne',one_rpow,one_rpow]
  ring

/-- Tangent in the exponent, uniform even as m tends to n. -/
lemma tangent (s : Steep m n) (hr : 0 < r) :
    -(1+n*log r)*r^(-n) ≤ V m n r := by
  have u := mul_le_mul_of_nonneg_left (add_one_le_exp ((n-m)*log r))
    (rpow_pos_of_pos hr (-n)).le
  have ht : r^(-n)*exp ((n-m)*log r) = r^(-m) := by
    rw [rpow_def_of_pos hr,← exp_add,rpow_def_of_pos hr]
    ring_nf
  rw [ht] at u
  rw [V,le_div_iff₀ (sub_pos.mpr s.1)]
  linarith only [mul_le_mul_of_nonneg_left u s.npos.le]

lemma well (s : Steep m n) (hr : 0 < r) : -1 ≤ V m n r := by
  apply le_trans _ (tangent s hr)
  have u := mul_le_mul_of_nonneg_left (add_one_le_exp (n*log r)) (rpow_pos_of_pos hr (-n)).le
  have ht : r^(-n)*exp (n*log r) = 1 := by
    rw [rpow_def_of_pos hr,← exp_add,show log r * -n+n*log r = 0 by ring,exp_zero]
  rw [ht] at u
  linarith only [u]

lemma attraction (s : Steep m n) (hr : 1 ≤ r) : V m n r ≤ -r^(-n) := by
  rw [V,div_le_iff₀ (sub_pos.mpr s.1)]
  have h := rpow_le_rpow_of_exponent_le hr (neg_le_neg s.1.le)
  linarith only [mul_le_mul_of_nonneg_left h s.npos.le]

lemma far_tangent (s : Steep m n) (hr : 1 ≤ r) {k : ℕ} (hk : 2*(k:ℝ) ≤ n) :
    -2 / r^k ≤ V m n r := by
  have h : 0 < r := zero_lt_one.trans_le hr
  have u := mul_le_mul_of_nonneg_left (add_one_le_exp (n*log r/2)) (rpow_pos_of_pos h (-n)).le
  have ht : r^(-n)*exp (n*log r/2) = r^(-(n/2)) := by
    rw [rpow_def_of_pos h,← exp_add,rpow_def_of_pos h]
    ring_nf
  rw [ht] at u
  have v := rpow_le_rpow_of_exponent_le hr (show -(n/2) ≤ -(k:ℝ) by linarith)
  rw [rpow_neg h.le (k:ℝ),rpow_natCast] at v
  rw [div_eq_mul_inv]
  apply le_trans _ (tangent s h)
  linarith only [u,v,rpow_pos_of_pos h (-n)]

lemma far (s : Steep m n) (hr : 1 ≤ r) : -2 / r^100 ≤ V m n r :=
  far_tangent s hr (by norm_num; linarith [s.2.1])

lemma far200 (s : Steep m n) (hr : 1 ≤ r) : -2 / r^200 ≤ V m n r := by
  rcases s.2.2 with hm|hn
  · have h := zero_lt_one.trans_le hr
    have hu := rpow_le_rpow_of_exponent_le hr (show -n ≤ -((200:ℕ):ℝ) by
      push_cast; linarith [s.2.1])
    rw [rpow_neg h.le ((200:ℕ):ℝ),rpow_natCast] at hu
    rw [div_eq_mul_inv,V,le_div_iff₀ (sub_pos.mpr s.1)]
    linarith only [mul_le_mul_of_nonneg_left hu (sub_pos.mpr s.1).le,
      mul_nonneg (sub_nonneg.mpr hm) (rpow_pos_of_pos h (-n)).le,
      mul_pos s.npos (rpow_pos_of_pos h (-m))]
  · exact far_tangent s hr (by norm_num; linarith)

/-- At a globally shortest bond this dominates the whole negative field. -/
lemma core (s : Steep m n) (hr : 0 < r) (h : r ≤ 0.98) : 150 ≤ V m n r * r^3 := by
  have t : 3 ≤ -(1+n*log r) := by
    have g : log r ≤ -0.02 := by linarith [log_le_sub_one_of_pos hr]
    linarith [mul_le_mul_of_nonneg_left g s.npos.le,s.2.1]
  have u : 50 ≤ r^(-n) * r^3 := by
    rw [← rpow_natCast r 3,← rpow_add hr]
    apply le_trans _ (rpow_le_rpow_of_exponent_ge hr (by linarith)
      (show -n+((3:ℕ):ℝ) ≤ -((197:ℕ):ℝ) by push_cast; linarith [s.2.1]))
    rw [rpow_neg hr.le,rpow_natCast,← one_div,le_div_iff₀ (pow_pos hr _)]
    have a := pow_le_pow_left₀ hr.le h 197
    exact (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 50)).trans (by norm_num)
  have v := (mul_le_mul_of_nonneg_right t (rpow_pos_of_pos hr (-n)).le).trans (tangent s hr)
  linarith only [mul_le_mul_of_nonneg_right v (pow_pos hr 3).le,u]
end Mie
