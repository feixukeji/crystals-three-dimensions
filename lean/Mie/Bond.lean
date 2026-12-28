import Mie.Well
noncomputable section
open Real
namespace Mie
variable {m n r u : ℝ}

def δ (n : ℝ) : ℝ := 0.0002/n

lemma delta_bounds (s : Steep m n) : 0 < δ n ∧ δ n ≤ 0.000001 := by
  have hn := s.npos
  exact ⟨div_pos (by norm_num) hn,(div_le_iff₀ hn).mpr (by linarith [s.2.1])⟩

private lemma scalar (z u : ℝ) (hu : 0 ≤ u) (hz : 2*u ≤ |z|) :
    (u/(1+u))^2 ≤ 1 - (1+z) * exp (-z) := by
  by_cases h : 0 ≤ 1+z
  · have hp : 0 < 2+z := by linarith
    calc
      _ ≤ (|z|/(2+z))^2 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_div_iff₀ (by positivity) hp]
        nlinarith only [hz,mul_le_mul_of_nonneg_left (le_abs_self z) hu]
      _ = 1 - (1+z) / (z/2+1)^2 := by
        rw [div_pow,sq_abs]
        rw [show z/2+1 = (2+z)/2 by ring,div_pow,div_div_eq_mul_div]
        field_simp
        ring
      _ ≤ _ := by
        rw [exp_neg,← div_eq_mul_inv]
        apply sub_le_sub_left
        apply div_le_div_of_nonneg_left h (pow_pos (by linarith) _)
        convert pow_le_pow_left₀ (show 0 ≤ z/2+1 by linarith) (add_one_le_exp (z/2)) 2 using 1
        rw [sq,← exp_add]; ring_nf
  · have t : u/(1+u) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    apply (pow_le_one₀ (by positivity) t).trans
    linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (exp_pos (-z)).le]

lemma bond_floor (s : Steep m n) (hr : 0 < r) (hr' : r ≤ 1.03)
    (hu : 0 ≤ u) (hb : 2.06*u ≤ n*|r-1|) :
    (u/(1+u))^2 ≤ 1 + V m n r := by
  have h : |r-1| ≤ 1.03*|log r| := by
    rcases le_total 1 r with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (log_nonneg h)]
      have t := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hr) hr.le
      rw [mul_sub,mul_inv_cancel₀ hr.ne'] at t
      linarith [mul_le_mul_of_nonneg_right hr' (log_nonneg h)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [log_le_sub_one_of_pos hr,neg_le_abs (log r),abs_nonneg (log r)]
  have ht : 2*u ≤ |n*log r| := by
    rw [abs_mul,abs_of_pos s.npos]
    linarith [mul_le_mul_of_nonneg_left h s.npos.le]
  apply (scalar _ _ hu ht).trans
  have e : exp (-(n*log r)) = r^(-n) := by rw [rpow_def_of_pos hr]; ring_nf
  rw [e]
  linarith only [tangent s hr]

lemma bond_bad (s : Steep m n) (hr : 0 < r) (hr' : r ≤ 1.03)
    (hd : δ n ≤ |r-1|) : 9e-9 ≤ 1 + V m n r := by
  have h := (div_le_iff₀ s.npos).mp hd
  apply le_trans _ (bond_floor s hr hr' (u := 0.000096) (by norm_num) (by linarith))
  norm_num

lemma bond_loss (s : Steep m n) (hr : 0.99 ≤ r) (hr' : r ≤ 1.03) :
    600 * (r-1)^2 ≤ 1 + V m n r ∧ 16 * (r-1) - 0.04 ≤ 1 + V m n r := by
  let t := |r-1|
  have lo : 0 ≤ t := abs_nonneg _
  have hi : t ≤ 0.03 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hu := bond_floor s (by linarith : 0 < r) hr' (u := 95*t) (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_right s.2.1 lo,lo])
  have h₁ : 0 < 1+95*t := by positivity
  constructor
  · have h₂ : 24.5*t ≤ 95*t/(1+95*t) := by
      rw [le_div_iff₀ h₁]
      nlinarith
    apply le_trans _ ((pow_le_pow_left₀ (by positivity) h₂ 2).trans hu)
    unfold t
    rw [mul_pow,sq_abs]
    nlinarith [sq_nonneg (r-1)]
  · apply le_trans _ hu
    have hl : r-1 ≤ t := le_abs_self _
    by_cases he : t ≤ 0.01
    · have h₂ : 40*t ≤ 95*t/(1+95*t) := by rw [le_div_iff₀ h₁]; nlinarith
      apply le_trans _ (pow_le_pow_left₀ (by positivity) h₂ 2)
      nlinarith [sq_nonneg (40*t-0.2)]
    · have h₂ : 16*(1+95*t)^2 ≤ 95^2*t := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge he)) (sub_nonneg.mpr hi)]
      rw [div_pow,le_div_iff₀ (pow_pos h₁ _)]
      linarith only [mul_le_mul_of_nonneg_right h₂ lo,
        mul_le_mul_of_nonneg_right hl (sq_nonneg (1+95*t)),sq_nonneg (1+95*t)]
end Mie
