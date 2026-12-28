import Mie.Omitted

noncomputable section
open scoped Classical
open Ground (E Rotation)
open Finset Real
namespace Mie
open Mie.Star Hcp
set_option maxHeartbeats 1100000

variable {m n A Q t : ℝ} {F : Finset E} {p : E} {U : Rotation} {i : Index}

def tailSlope (n : ℝ) := n^2*(1.90^2:ℝ)^(-(n/2))
lemma tailSlope_nn (n : ℝ) : 0 ≤ tailSlope n := by unfold tailSlope; positivity

lemma tailSlope_bounds (s : Steep m n) :
    n*tailSlope n ≤ 1e-48 ∧ tailSlope n ≤ 1e-50 ∧ tailSlope n ≤ 5e-9*gain n := by
  have e := decay4 s (b:=1/(1.90^2)) (by norm_num) (by norm_num)
  rw [one_div,inv_rpow (by norm_num),← rpow_neg (by norm_num)] at e
  have hb : n*tailSlope n ≤ 1e-48 := by
    have b := mul_le_mul_of_nonneg_right s.2.1 (mul_nonneg s.npos.le (tailSlope_nn n))
    unfold tailSlope at *
    linarith only [e,b]
  refine ⟨hb,by linarith only [hb,mul_le_mul_of_nonneg_right s.2.1 (tailSlope_nn n)],?_⟩
  have d := decay4 s (b:=(8/3)/(1.90^2)) (by norm_num) (by norm_num)
  have k : n^2 * ((8/3:ℝ)/(1.90^2))^(n/2) ≤ 5e-9 := by
    have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) s.2.1 2)
      (mul_nonneg (sq_nonneg n) (rpow_pos_of_pos (by norm_num : (0:ℝ)<(8/3)/(1.90^2)) (n/2)).le)
    linarith only [t,d]
  rw [tailSlope,ratio (c:=8/3) (by norm_num) (by norm_num) n,← mul_assoc]
  exact mul_le_mul_of_nonneg_right k (gain_pos _).le

lemma band_rate (s : Steep m n) (ht : 1 ≤ t) :
    n^2*((1.90*t)^2)^(-(n/2)) ≤ tailSlope n/t^200 := by
  rw [mul_pow,mul_rpow (by positivity) (by positivity),← mul_assoc,tailSlope,
    ← rpow_two t,← rpow_mul (by linarith : 0 ≤ t)]
  have h := rpow_le_rpow_of_exponent_le ht (by push_cast; linarith [s.2.1] :
    2 * -(n/2) ≤ -((200:ℕ):ℝ))
  rw [rpow_neg (by linarith : 0 ≤ t),rpow_natCast] at h
  rw [div_eq_mul_inv _ (t^200)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma distant_min (h : nearBox A Q) (hi : i ∉ remainderSet) :
    (1.90*scale i)^2 ≤ lensq A Q i := by
  rw [← actual h]
  apply pow_le_pow_left₀ (by linarith [scale_one i])
  linarith only [(norm_comparison h i).1,norm_distant hi,scale_one i]

lemma distant_slope (s : Steep m n) (h : nearBox A Q) (hi : i ∉ remainderSet) :
    0 ≤ slopeV m n (lensq A Q i) ∧ slopeV m n (lensq A Q i) ≤ tailSlope n/(scale i)^200 := by
  have b := distant_min h hi
  have z : 1 ≤ (1.90*scale i)^2 := by nlinarith [scale_one i]
  have r := slope_bound s (z.trans b)
  exact ⟨r.1,r.2.trans ((mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos
    (zero_lt_one.trans_le z) b (by linarith [s.npos] : -(n/2) ≤ 0)) (sq_nonneg n)).trans
      (band_rate s (scale_one i)))⟩

lemma scale_sum (T : Finset Index) :
    ∑ i ∈ T \ remainderSet, 1/(scale i)^12 ≤ (2000:ℝ) := by
  let R := T \ remainderSet
  have d (i) (hi : i ∈ R) : 1.91 ≤ ‖point 0 i‖ := by
    linarith only [norm_distant (mem_sdiff.mp hi).2,scale_one i]
  have ha := point_apart ideal_box R
  rw [shape_unit] at ha
  have e := dyadic12 le_rfl (by norm_num) (by norm_num : (0.99:ℝ) ≤ 1.91) ha
    (p:=0) (by
      intro q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      rw [dist_zero_left]; exact d i hi)
  rw [sum_image (point_inj _).injOn] at e
  simp only [dist_zero_left] at e
  have t (i) (hi : i ∈ R) : 1/(scale i)^12 ≤ 2048*(2/‖point 0 i‖^12) := by
    have l := d i hi
    have k := scale_one i
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (scale_upper i) 12]
  have u := sum_le_sum t
  rw [← mul_sum] at u
  change (∑ i ∈ R, 1/scale i^12) ≤ _
  linarith only [u,e]

def shiftSq (n A Q : ℝ) (F : Finset E) (p : E) (U : Rotation) (i : Index) :=
  if Active n A Q F p (scale i) then
    dist p (locate F p (shape A Q) U i)^2 - lensq A Q i else 0

lemma shift_bound (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (hp : p ∈ F)
    (hf : Framed n A Q F p U) (i : Index) :
    |shiftSq n A Q F p U i| ≤ 5e7 * scale i^9 * √(weightedWork n A Q F p) := by
  have l := scale_one i
  rw [shiftSq]
  split
  · next u =>
    have d := located_length.trans (u.located s h ha hp hf).2
    have t := d.trans (u.tolerance_le l)
    rw [← actual h.1,sq_sub_sq, mul_comm]
    have e : |dist p (locate F p (shape A Q) U i)+‖point (shape A Q) i‖| ≤ 5*scale i := by
      rw [abs_of_nonneg (by positivity)]
      linarith only [abs_le.mp t,(norm_comparison h.1 i).2,scale_upper i,l]
    rw [abs_mul]
    have a := mul_le_mul d e (abs_nonneg _) (by unfold tolerance; positivity)
    unfold tolerance at a
    linarith only [a]
  · rw [abs_zero]; positivity

lemma distant_tangent (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (hp : p ∈ F) (hf : Framed n A Q F p U) (hi : i ∉ remainderSet) :
    term m n (shape A Q) i + slopeV m n (lensq A Q i)*shiftSq n A Q F p U i -
      (3e-33*weightedWork n A Q F p)*(1/scale i^12) ≤
      if Active n A Q F p (scale i) then V m n (dist p (locate F p (shape A Q) U i)) else 0 := by
  let q := locate F p (shape A Q) U i
  let t := scale i
  have ht : 1 ≤ t := scale_one i
  have hn := weighted_nn n A Q F p
  have nt := s.npos
  have l : 1 ≤ (1.90*t)^2 := by nlinarith
  have z := distant_min h.1 hi
  split
  · next u =>
    have v := tangent_lower s l z (pow_le_pow_left₀ (by positivity)
      (u.length s h ha hp hf hi).le 2)
    rw [W_eq m n (sq_nonneg _),sqrt_sq dist_nonneg] at v
    rw [term_eq _ _ h.1]
    have b := pow_le_pow_left₀ (abs_nonneg _) (shift_bound s h ha hp hf i) 2
    rw [sq_abs,mul_pow,mul_pow,← pow_mul,sq_sqrt hn] at b
    have c : n*(n^2*((1.90*t)^2)^(-(n/2)))*shiftSq n A Q F p U i ^ 2 ≤
        (3e-33*weightedWork n A Q F p)*(1/t^12) := by
      apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (band_rate s ht) nt.le)
        b (sq_nonneg _) (mul_nonneg nt.le (div_nonneg (tailSlope_nn _) (by positivity))))
      change n*(tailSlope n/t^200)*(5e7^2*t^18*weightedWork n A Q F p) ≤ _
      rw [← mul_div_assoc,div_mul_eq_mul_div,← mul_div_assoc,mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (tailSlope_bounds s).1
        (show 0 ≤ t^30*weightedWork n A Q F p by positivity),
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 30 ≤ 200)) hn,
        mul_nonneg (pow_nonneg (by linarith : 0 ≤ t) 30) hn]
    rw [shiftSq,ite_eq_left u] at c ⊢
    change _ ≤ V m n (dist p q)
    unfold q t at *
    linarith only [c,v]
  · next u =>
    have a : 1 ≤ ‖point (shape A Q) i‖ := by
      linarith only [(norm_comparison h.1 i).1,norm_distant hi,scale_one i]
    rw [shiftSq,ite_eq_right u,term]
    have e : 0 ≤ 3e-33*weightedWork n A Q F p*(1/scale i^12) := by
      have := scale_one i; positivity
    linarith only [e,attraction s a,rpow_nonneg (norm_nonneg (point (shape A Q) i)) (-n)]
end Mie
