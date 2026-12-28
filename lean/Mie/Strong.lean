import Mie.Tangent

/-! Lower tangents in squared distance, uniform in the difference of
exponents. Only the point of tangency needs to be on the compressed side. -/
noncomputable section
open Real
namespace Mie.Hcp
set_option maxHeartbeats 1100000
variable {m n x y : ℝ}

private lemma left_increase (s : Steep m n) (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1) :
    2000*(y-x) ≤ slopeV m n y - slopeV m n x := by
  let d := (m-n)/2
  have hd : 0 < d := by unfold d; linarith [s.1]
  have hp := hx.trans_le h
  have hn := s.npos
  have pow (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) (k : ℝ) (hk : k ≤ 0) :
      1 ≤ t^k := by simpa using rpow_le_rpow_of_nonpos ht hu hk
  have hy' := pow y hp hy (-d) (by linarith)
  have b : d*(y-x) ≤ x^(-d)-y^(-d) := by
    have t : y-x ≤ log (y/x) := by
      rw [log_div hp.ne' hx.ne',← neg_sub (log x),← log_div hx.ne' hp.ne']
      have hu : x/y ≤ 1-(y-x) := by rw [div_le_iff₀ hp]; nlinarith
      linarith [log_le_sub_one_of_pos (by positivity : 0 < x/y)]
    have z : d*(y-x)+1 ≤ (x/y)^(-d) := by
      rw [rpow_def_of_pos (by positivity),log_div hx.ne' hp.ne']
      rw [log_div hp.ne' hx.ne'] at t
      linarith only [mul_le_mul_of_nonneg_left t hd.le,add_one_le_exp ((log x-log y)* -d)]
    have e := mul_le_mul_of_nonneg_right z (rpow_pos_of_pos hp (-d)).le
    rw [← mul_rpow (by positivity) hp.le,div_mul_cancel₀ _ hp.ne'] at e
    linarith only [e,mul_le_mul_of_nonneg_left hy' (mul_nonneg hd.le (sub_nonneg.mpr h))]
  have pos := coef_pos s
  have ab := rpow_le_rpow_of_nonpos hx h (by linarith : -(n/2)-1 ≤ 0)
  have lo := pow y hp hy (-(n/2)-1) (by linarith)
  have p : 2000 ≤ coef m n * d := by
    have eq : coef m n * d = m*n/4 := by
      have hm := (sub_pos.mpr s.1).ne'
      unfold coef d; field_simp; ring
    rw [eq]
    nlinarith [s.2.1,s.1]
  have fact (a : ℝ) (ha : 0 < a) :
      slopeV m n a = coef m n * (a^(-(n/2)-1) * (1-a^(-d))) := by
    rw [slopeV,rpow_sub_one ha.ne']; unfold d; ring
  rw [fact _ hx,fact _ hp,← mul_sub]
  apply le_trans (mul_le_mul_of_nonneg_right p (sub_nonneg.mpr h))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pos.le
  linarith only [b,mul_le_mul_of_nonneg_right ab (show 0 ≤ x^(-d)-1 by
    linarith [mul_nonneg hd.le (sub_nonneg.mpr h)]),
    mul_le_mul_of_nonneg_right lo (show 0 ≤ x^(-d)-y^(-d) from
      (mul_nonneg hd.le (sub_nonneg.mpr h)).trans b)]

private lemma right_slope (s : Steep m n) (hy : 1 ≤ y) (ht : n*(y-1) ≤ 0.001) :
    2000*(y-1) ≤ slopeV m n y := by
  have h := zero_lt_one.trans_le hy
  have hn := s.npos
  have hd := sub_pos.mpr s.1
  have hu : y ≤ 1.01 := by nlinarith [s.2.1]
  have b : 0.9 ≤ y^(-(n/2)) := by
    rw [rpow_def_of_pos h]
    linarith only [ht,add_one_le_exp (log y * -(n/2)),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) hn.le]
  have l : (y-1)/2 ≤ log y := by
    have hl : (y-1)/2 ≤ 1-y⁻¹ := by
      rw [← one_div,le_sub_comm,div_le_iff₀ h]; nlinarith
    exact hl.trans (one_sub_inv_le_log_of_pos h)
  let u := (m-n)*(y-1)/4
  have uh : 0 ≤ u := div_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hy)) (by norm_num)
  have hl : u/(1+u) ≤ 1-y^(-((m-n)/2)) := by
    rw [rpow_neg h.le,le_sub_comm,← one_div,show 1-u/(1+u) = 1/(1+u) by
      field_simp; ring]
    apply one_div_le_one_div_of_le (by positivity)
    rw [rpow_def_of_pos h]
    unfold u
    linarith only [add_one_le_exp (log y*((m-n)/2)),mul_le_mul_of_nonneg_left l hd.le]
  have mc : n*(1+u) ≤ 1.1*m := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left ht hd.le,hd,hn]
  rw [slopeV,le_div_iff₀ h]
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left b (coef_pos s).le)
    hl (by positivity) (mul_pos (coef_pos s) (rpow_pos_of_pos h _)).le)
  have v : 2000*y*(1+u) ≤ 0.9*m*n/8 := by
    have t := mul_le_mul_of_nonneg_left mc (show (0:ℝ) ≤ 11 by norm_num)
    have k := mul_le_mul_of_nonneg_right s.2.1 (show 0 ≤ 1+u by positivity)
    linarith only [t,k,mul_le_mul_of_nonneg_right hu (show 0 ≤ 1+u by positivity),
      mul_le_mul_of_nonneg_left s.2.1 s.mpos.le,s.mpos]
  rw [coef,← mul_div_assoc,le_div_iff₀ (by positivity),div_mul_eq_mul_div,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have e := mul_le_mul_of_nonneg_right v (mul_nonneg hd.le (sub_nonneg.mpr hy))
  unfold u at *
  linarith only [e]

lemma first_increase (s : Steep m n) (hx : 0 < x) (h : x ≤ y) (ha : x ≤ 1)
    (ht : n*(y-1) ≤ 0.001) : 2000*(y-x) ≤ slopeV m n y - slopeV m n x := by
  rcases le_total y 1 with hy|hy
  · exact left_increase s hx h hy
  · have e := left_increase s hx ha le_rfl
    rw [show slopeV m n 1 = 0 by simp [slopeV]] at e
    linarith only [e,right_slope s hy ht]

theorem first_tangent (s : Steep m n) (hx : 0 < x) (ha : x ≤ 1)
    (hy : 0 < y) (ht : n*(y-1) ≤ 0.001) :
    W m n x + slopeV m n x*(y-x) + 1000*(y-x)^2 ≤ W m n y := by
  let f := fun z => W m n z - slopeV m n x*(z-x) - 1000*(z-x)^2
  let g := fun z => slopeV m n z - slopeV m n x - 2000*(z-x)
  have df (z : ℝ) (hz : 0 < z) : HasDerivAt f (g z) z := by
    have d := (hasDerivAt_id' z).sub_const x
    convert! ((slope_deriv m n hz).sub (d.const_mul (slopeV m n x))).sub
      ((d.pow 2).const_mul 1000) using 1
    simp [g]; ring
  have step {u v : ℝ} (hu : 0 < u) (h : u < v) :
      ∃ z, u < z ∧ z < v ∧ f v - f u = g z * (v-u) := by
    obtain ⟨z,⟨l,r⟩,e⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z hz => (df z (hu.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => df z (hu.trans hz.1))
    exact ⟨z,l,r,((eq_div_iff (sub_pos.mpr h).ne').mp e).symm⟩
  suffices f x ≤ f y by unfold f at this; linarith
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨z,l,r,e⟩ := step hx h
    have t : n*(z-1) ≤ 0.001 := (mul_le_mul_of_nonneg_left
      (sub_le_sub_right r.le 1) s.npos.le).trans ht
    have hg : 0 ≤ g z := sub_nonneg.mpr (first_increase s hx l.le ha t)
    exact sub_nonneg.mp ((mul_nonneg hg (sub_nonneg.mpr h.le)).trans e.ge)
  · rw [h]
  · obtain ⟨z,l,r,e⟩ := step hy h
    have t := mul_nonpos_of_nonneg_of_nonpos s.npos.le (sub_nonpos.mpr ha)
    have hg : g z ≤ 0 := by
      unfold g
      linarith only [first_increase s (hy.trans l) r.le (r.le.trans ha) (t.trans (by norm_num))]
    exact sub_nonpos.mp (e.le.trans (mul_nonpos_of_nonpos_of_nonneg hg (sub_nonneg.mpr h.le)))

end Mie.Hcp
