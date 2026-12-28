import Mie.Shape

/-! Increase A and decrease Q by the same amount. The second shell
is unchanged. The decrease from the two vertical sites dominates
the sum over every site beyond them. -/
noncomputable section
open scoped Classical
open Ground Finset Filter Topology
namespace Mie.Hcp
variable {m n A Q t : ℝ}

private lemma mvt (m n : ℝ) {x y : ℝ} (hx : 0 < x) (h : x < y) :
    ∃ z, x < z ∧ z < y ∧ W m n y - W m n x = slopeV m n z * (y-x) := by
  obtain ⟨z,⟨l,u⟩,hz⟩ := exists_hasDerivAt_eq_slope (W m n) (slopeV m n) h
    (fun z hz => (slope_deriv m n (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => slope_deriv m n (hx.trans hz.1))
  exact ⟨z,l,u,((eq_div_iff (sub_pos.mpr h).ne').mp hz).symm⟩

lemma third_step (s : Steep m n) (h : nearBox A Q) (ht : 0 < t)
    (h' : nearBox (A+t) (Q-t)) :
    unitSlope m n*t ≤ W m n (third A Q) - W m n (third (A+t) (Q-t)) := by
  obtain ⟨hl,hu⟩ := third_range h
  obtain ⟨hl',hu'⟩ := third_range h'
  have hd : third (A+t) (Q-t) < third A Q := by unfold third; linarith
  obtain ⟨z,h₁,h₂,e⟩ := mvt m n (by linarith) hd
  have low := third_lower s (hl'.trans h₁.le) (h₂.le.trans hu)
  rw [e,show third A Q - third (A+t) (Q-t) = 16/3*t by unfold third; ring]
  linarith only [mul_le_mul_of_nonneg_right low ht.le,mul_pos (unit_pos s) ht]

lemma power_compare {r z : ℝ} (hr : 3 ≤ r^2) (hr' : 0 < r)
    (hz : 0.999*r^2 ≤ z) :
    2*(2.67/z)^100*r^2 ≤ 2.68^100 * (2/r^198) := by
  have hu : 2.67/z ≤ 2.68/(r^2) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  calc
    _ ≤ 2*(2.68/(r^2))^100*r^2 := by
      have h : 0 < z := by linarith
      gcongr
    _ = _ := by
      rw [div_pow,← pow_mul,show 2*100 = 198+2 from rfl,pow_add]
      field_simp

lemma tail_step (s : Steep m n) (h : nearBox A Q) (ht : 0 < t)
    (h' : nearBox (A+t) (Q-t)) (i : Index) (hi : i ∉ inner) :
    term m n (shape (A+t) (Q-t)) i - term m n (shape A Q) i ≤
    unitSlope m n * t * (2.68^100 * (2/‖point 0 i‖^198)) := by
  rw [term_eq m n h,term_eq m n h']
  let r := ‖point 0 i‖
  let x := lensq A Q i
  let y := lensq (A+t) (Q-t) i
  have hr : 3 ≤ r^2 := outside_ideal i hi
  have hr' : 0 < r := by nlinarith [show 0 ≤ r from norm_nonneg _]
  have hx : 0.999*r^2 ≤ x := comparison h i
  have hy : 0.999*r^2 ≤ y := comparison h' i
  have hu := unit_pos s
  have he : y - x ≤ t*r^2 := by
    have ha : (0:ℝ) ≤ ver i := by exact_mod_cast ver_nn i
    unfold x y lensq r
    linarith only [congrArg (fun a : ℝ => t*a) (ideal_sq i),mul_nonneg ht.le ha]
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · obtain ⟨z,h₁,_,e⟩ := mvt m n (by linarith) hxy
    rw [e]
    have hl : 2.67 ≤ z := by linarith
    calc
      _ ≤ 2*unitSlope m n*(2.67/z)^100 * (t*r^2) :=
        mul_le_mul (slope_upper s hl) he (sub_nonneg.mpr hxy.le) (by
          have : 0 < z := by linarith
          positivity)
      _ = unitSlope m n*t*(2*(2.67/z)^100*r^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (power_compare hr hr' (hx.trans h₁.le))
        (mul_pos hu ht).le
  · change W m n y - W m n x ≤ _
    rw [hxy,sub_self]; positivity
  · obtain ⟨z,h₁,_,e⟩ := mvt m n (by linarith) hxy
    have hn := mul_nonneg (slope_pos s (by linarith : 2 ≤ z)) (sub_nonneg.mpr hxy.le)
    apply le_trans _ (by positivity : (0:ℝ) ≤ unitSlope m n*t*(2.68^100*(2/‖point 0 i‖^198)))
    change W m n y - W m n x ≤ 0
    linarith only [e,hn]

lemma ideal_tail {T : Finset Index} (ht : ∀ i ∈ T, i ∉ inner) :
    ∑ i ∈ T, 2.68^100 * (2/‖point 0 i‖^198) ≤ (1:ℝ) := by
  have h₀ : shape 1 1 = 0 := by norm_num [shape,Prod.ext_iff]
  have ha := point_apart ideal_box T
  rw [h₀] at ha
  have lo (q) (hq : q ∈ T.image (point 0)) : 1.73 ≤ dist (0:E) q := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    rw [dist_zero_left]
    nlinarith [outside_ideal i (ht i hi), norm_nonneg (point 0 i)]
  have u := dyadic (by decide : 100 ≤ 198) (by norm_num) (by norm_num) ha lo
  rw [sum_image (point_inj _).injOn] at u
  simp only [dist_zero_left] at u
  rw [← mul_sum]
  linarith only [u]

theorem axial_step (s : Steep m n) (h : nearBox A Q) (ht : 0 < t)
    (h' : nearBox (A+t) (Q-t)) :
    2*e m n (shape (A+t) (Q-t)) - 2*e m n (shape A Q) ≤
    firstSum m n (A+t) (Q-t) - firstSum m n A Q - unitSlope m n*t := by
  apply le_of_tendsto (Filter.Tendsto.sub (series s _) (series s _))
  filter_upwards [eventually_ge_atTop inner] with F hF
  have sub : ∀ i ∈ F \ inner, i ∉ inner := fun _ hi => (mem_sdiff.mp hi).2
  have u := sum_le_sum (s := F \ inner) (fun i hi => tail_step s h ht h' i (sub i hi))
  rw [sum_sub_distrib,← mul_sum] at u
  have v := u.trans (mul_le_mul_of_nonneg_left (ideal_tail sub) (mul_pos (unit_pos s) ht).le)
  rw [← sum_sdiff hF,← sum_sdiff (f := term m n (shape A Q)) hF,
    shells s h,shells s h',show A+t+(Q-t) = A+Q by ring]
  linarith only [v,third_step s h ht h']
end Mie.Hcp
