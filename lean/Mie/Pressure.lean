import Mie.Strong
import Mie.Stress

/-! Extract the contribution of every shell beyond the first two
from the two independent stationarity equations. -/
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Mie.Hcp
set_option maxHeartbeats 1200000
variable {m n A Q : ℝ}

def pressure (m n A Q T : ℝ) := slopeV m n T + slopeV m n (A+Q)
def innerRate (m n A Q u v : ℝ) :=
  6*(pressure m n A Q A*u + pressure m n A Q Q*v) +
  2*slopeV m n (third A Q)*(4*v-4*u/3)
def loadTerm (m n A Q u v : ℝ) (i : Index) :=
  slopeV m n (lensq A Q i) * rate u ((3*v-u)/2) i

lemma rate_inner (m n A Q u v : ℝ) :
    ∑ i ∈ inner, loadTerm m n A Q u v i = innerRate m n A Q u v := by
  obtain ⟨h,c₁,c₂,c₃,c₄,_⟩ := counts
  have ht (i) (hi : i ∈ inner) : loadTerm m n A Q u v i =
      (if inShell 9 0 i then slopeV m n A*u else 0) +
      (if inShell 3 6 i then slopeV m n Q*v else 0) +
      (if inShell 12 6 i then slopeV m n (A+Q)*(u+v) else 0) +
      (if inShell 0 24 i then slopeV m n (third A Q)*(4*v-4*u/3) else 0) := by
    rcases h i hi with k|k|k|k|k <;>
      simp [inShell,k.1,k.2,loadTerm,lensq,rate,third] <;> ring_nf
  rw [sum_congr rfl ht]
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,c₁,c₂,c₃,c₄,innerRate,pressure]
  push_cast; ring

theorem BoxMin.balance (h : BoxMin m n A Q) (s : Steep m n) (u v : ℝ) :
    Tendsto (fun T : Finset Index => ∑ i ∈ T \ inner, loadTerm m n A Q u v i)
      atTop (𝓝 (-innerRate m n A Q u v)) := by
  have t : Tendsto (fun T : Finset Index => ∑ i ∈ T, loadTerm m n A Q u v i) atTop (𝓝 0) :=
    stress_zero s h u ((3*v-u)/2)
  rw [← zero_sub]
  apply (t.sub_const _).congr'
  filter_upwards [eventually_ge_atTop inner] with T hT
  rw [← rate_inner,← sum_sdiff hT,add_sub_cancel_right]

lemma BoxMin.balance_bound (h : BoxMin m n A Q) (s : Steep m n) (u v : ℝ) :
    |innerRate m n A Q u v| ≤ unitSlope m n * (|u|+|(3*v-u)/2|) := by
  let c := |u|+|(3*v-u)/2|
  rw [← abs_neg]
  apply le_of_tendsto (h.balance s u v).abs
  filter_upwards with T
  have hc : 0 ≤ c := by unfold c; positivity
  have hu := unit_pos s
  have ht (i) (hi : i ∈ T \ inner) :
      |loadTerm m n A Q u v i| ≤
      unitSlope m n*c*(2.68^100 * (2/‖point 0 i‖^198)) := by
    have hr := outside_ideal i (mem_sdiff.mp hi).2
    have hz := comparison h.1 i
    have h₁ : 2.67 ≤ lensq A Q i := by linarith
    rw [loadTerm,abs_mul,abs_of_nonneg (slope_pos s (by linarith : 2 ≤ lensq A Q i))]
    apply le_trans (mul_le_mul (slope_upper s h₁) (rate_bound _ _ _) (abs_nonneg _)
      (by have : 0 < lensq A Q i := by linarith
          positivity))
    have e := power_compare hr (by nlinarith [norm_nonneg (point 0 i)]) hz
    unfold c
    linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg hu.le hc)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (ideal_tail fun _ hi => (mem_sdiff.mp hi).2)
    (mul_nonneg hu.le hc)).trans_eq (mul_one _)

lemma BoxMin.pressures (h : BoxMin m n A Q) (s : Steep m n) :
    |pressure m n A Q A| ≤ 3*slopeV m n (third A Q) ∧
    |pressure m n A Q Q| ≤ 3*slopeV m n (third A Q) := by
  have a := h.balance_bound s 1 0
  have q := h.balance_bound s 0 1
  norm_num [innerRate] at a q
  have b := third_lower s (third_range h.1).1 (third_range h.1).2
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [b,abs_le.mp a,abs_le.mp q,unit_pos s]

lemma third_tiny (h : nearBox A Q) (s : Steep m n) :
    slopeV m n (third A Q) ≤ 0.001*slopeV m n (A+Q) := by
  let z := A+Q
  let t := third A Q
  let d := -((m-n)/2)
  have hz : 1.999 ≤ z ∧ z ≤ 2.001 := by
    unfold z; obtain ⟨_,_,_,_⟩ := h; constructor <;> linarith
  have ht : 2.66 ≤ t ∧ t ≤ 2.67 := by
    unfold t third; obtain ⟨_,_,_,_⟩ := h; constructor <;> linarith
  have z0 : 0 < z := by linarith
  have t0 : 0 < t := by linarith
  have hd : d ≤ 0 := by unfold d; linarith [s.1]
  have u : 1-t^d ≤ 2*(1-z^d) := by
    have e := rpow_le_rpow_of_nonpos t0 (by nlinarith : t ≤ z*z) hd
    rw [mul_rpow z0.le z0.le] at e
    linarith only [sq_nonneg (1-z^d),e]
  have v : t^(-(n/2)) ≤ 0.0001*z^(-(n/2)) := by
    rw [ratio t0 z0 n]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have e : z/t ≤ 0.8 := by rw [div_le_iff₀ t0]; linarith
    apply (rpow_le_rpow_of_exponent_ge (by positivity) (by linarith)
      (show ((100:ℕ):ℝ) ≤ n/2 by push_cast; linarith [s.2.1])).trans
    rw [rpow_natCast]
    exact (pow_le_pow_left₀ (by positivity) e _).trans (by norm_num)
  have dt : t^d ≤ 1 := by simpa using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t) hd
  have c := coef_pos s
  have a := mul_le_mul v u (sub_nonneg.mpr dt) (by positivity)
  change slopeV m n t ≤ 0.001*slopeV m n z
  rw [slopeV,slopeV,← mul_div_assoc]
  apply le_trans (b := 0.001*(coef m n*z^(-(n/2))*(1-z^d))/t)
  · exact div_le_div_of_nonneg_right (by
      change coef m n*t^(-(n/2))*(1-t^d) ≤ _
      linarith only [mul_le_mul_of_nonneg_left a c.le,
        mul_nonneg (mul_pos c (rpow_pos_of_pos t0 (-(n/2)))).le (sub_nonneg.mpr dt)]) t0.le
  · exact div_le_div_of_nonneg_left (by have : 0 ≤ 1-z^d := by linarith
                                        positivity) z0 (by linarith)

lemma BoxMin.compressed (h : BoxMin m n A Q) (s : Steep m n) {T : ℝ}
    (e : T = A ∨ T = Q) :
    0 < T ∧ T ≤ 1 ∧ 1-T ≤ lip n/1000 ∧ W m n T ≤ -1+lip n^2/500 := by
  have ht : |pressure m n A Q T| ≤ 3*slopeV m n (third A Q) := by
    rcases e with rfl|rfl
    · exact (h.pressures s).1
    · exact (h.pressures s).2
  have tz : 0 < T := by obtain ⟨_,_,_,_⟩ := h.1; rcases e with rfl|rfl <;> linarith
  have z : 1.999 ≤ A+Q := by linarith [h.1.1,h.1.2.2.1]
  have hz := slope_bound s (by linarith : 1 ≤ A+Q)
  have hl : slopeV m n (A+Q) ≤ lip n := hz.2.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (by norm_num) z (by linarith [s.npos] : -(n/2) ≤ 0)) (sq_nonneg n))
  unfold pressure at ht
  have hs : -2*lip n ≤ slopeV m n T ∧ slopeV m n T ≤ 0 := by
    constructor <;> linarith only [abs_le.mp ht,third_tiny h.1 s,hl,hz.1]
  have h₁ : T ≤ 1 := by
    by_contra! eq
    have u : T^(-((m-n)/2)) < 1 := by
      simpa using rpow_lt_rpow_of_exponent_lt eq (show -((m-n)/2) < 0 by linarith [s.1])
    exact (not_lt.mpr hs.2) (div_pos (mul_pos (mul_pos (coef_pos s) (rpow_pos_of_pos tz _))
      (sub_pos.mpr u)) tz)
  have w := first_tangent s tz h₁ zero_lt_one (by norm_num)
  have f := first_increase s tz h₁ h₁ (by norm_num)
  rw [W_eq m n zero_le_one,sqrt_one,V_one s] at w
  rw [show slopeV m n 1 = 0 by simp [slopeV]] at f
  have l : 1-T ≤ lip n/1000 := by linarith only [f,hs.1]
  exact ⟨tz,h₁,l,by linarith only [w,sq_nonneg (1-T),
    mul_le_mul_of_nonneg_right hs.1 (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_left l (lip_nn n)]⟩

end Mie.Hcp
