import Mie.DistanceRates

/-! A directional estimate for squared distances suffices. There is
no Taylor remainder or potential in the remaining geometric inequality. -/
noncomputable section
open scoped Classical
open Ground (E Rotation)
open Ground.Star Finset Filter Topology
namespace Mie
open Hcp
set_option maxHeartbeats 1300000
variable {m n A Q : ℝ} {F : Finset E} {p : E} {U : Rotation} {T : Finset Index}

def discrepancy (n A Q : ℝ) (F : Finset E) (p : E) (U : Rotation) (i : Index) :=
  if Clear n F p 80 then
    shiftSq n A Q F p U i - lensq (strainA A F p) (strainQ Q F p) i else 0

def reserve (n A Q : ℝ) (F : Finset E) :=
  1e50 * (∑ p ∈ F, work n A Q F p) +
  1e5 * ((∑ p ∈ F, bad n F p) + ∑ p ∈ F, cubic n F p)

def MomentBound (n A Q : ℝ) (F : Finset E) :=
  ∃ frames : I → E → Rotation,
    (∀ l p, p ∈ F → Clear n F p 80 → Framed n A Q F p (frames l p)) ∧
    ∀ i ∉ remainderSet, -(reserve n A Q F)*(scale i)^188 ≤
      ∑ l, ∑ p ∈ F, discrepancy n A Q F p (frames l p) i

lemma reserve_nn (n A Q : ℝ) (F : Finset E) : 0 ≤ reserve n A Q F :=
  add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => work_nn _ _ _ _ _))
    (mul_nonneg (by norm_num) (add_nonneg (sum_nonneg fun _ _ => bad_nn _ _ _)
      (sum_nonneg fun _ _ => cubic_nn _ _ _)))

def truncated (m n A Q : ℝ) (F : Finset E) (T : Finset Index) (p : E) :=
  if Clear n F p 80 then remote m n F p -
    ∑ i ∈ T \ remainderSet, linearRef m n A Q F p i else 0

lemma distant_row_bound (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (hp : p ∈ F) (hf : Clear n F p 80 → Framed n A Q F p U) (ht : CoversLabels A Q F T) :
    (∑ i ∈ T \ remainderSet, slopeV m n (lensq A Q i) * discrepancy n A Q F p U i) -
      6e-30*weightedWork n A Q F p - 4e-8*gain n*radiusCost n A Q F p ≤ truncated m n A Q F T p := by
  have w := weighted_nn n A Q F p
  by_cases hd : Clear n F p 80
  · have t := sum_le_sum (s:=T \ remainderSet) fun _ hi => distant_tangent s h ha hp (hf hd)
      (mem_sdiff.mp hi).2
    have b := mul_le_mul_of_nonneg_left (scale_sum T) (show 0 ≤ 3e-33*weightedWork n A Q F p by positivity)
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum] at t
    have z (i) : slopeV m n (lensq A Q i)*discrepancy n A Q F p U i =
        slopeV m n (lensq A Q i)*shiftSq n A Q F p U i - loadTerm m n A Q
          (strainA A F p) (strainQ Q F p) i := by
      rw [discrepancy,ite_eq_left hd,mul_sub]; rfl
    simp only [z,sum_sub_distrib,truncated,hd,ite_true,linearRef,sum_add_distrib]
    linarith only [t,b,remote_cover s h ha hp hd (hf hd) ht]
  · simp only [discrepancy,hd,ite_false,mul_zero,sum_const_zero,truncated]
    linarith only [w,mul_nonneg (gain_pos n).le (radius_nn n A Q F p)]

lemma directional_sum (s : Steep m n) (h : BoxMin m n A Q)
    (d : Index → ℝ) (R : ℝ) (hr : 0 ≤ R)
    (hd : ∀ i ∉ remainderSet, -R*scale i^188 ≤ d i) (T : Finset Index) :
    -(2000*tailSlope n*R) ≤ ∑ i ∈ T \ remainderSet, slopeV m n (lensq A Q i)*d i := by
  have hn := tailSlope_nn n
  have t (i) (hi : i ∈ T \ remainderSet) :
      -(tailSlope n*R)*(1/scale i^12) ≤ slopeV m n (lensq A Q i) * d i := by
    have l := (mem_sdiff.mp hi).2
    have a := distant_slope s h.1 l
    have b : 0 < scale i := zero_lt_one.trans_le (scale_one _)
    apply le_trans _ (mul_le_mul_of_nonneg_left (hd i l) a.1)
    apply le_trans _ (mul_le_mul_of_nonpos_right a.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (by positivity)))
    apply le_of_eq
    rw [show (200:ℕ) = 12+188 from rfl,pow_add]
    field_simp
  have u := sum_le_sum t
  rw [← mul_sum] at u
  linarith only [u,mul_le_mul_of_nonneg_left (scale_sum T) (mul_nonneg hn hr)]

lemma distant_sum_bound (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (ht : CoversLabels A Q F T) (hm : MomentBound n A Q F) :
    -(2000*tailSlope n*reserve n A Q F) -
      12*(6e-30*∑ p ∈ F, weightedWork n A Q F p) -
      12*(4e-8*gain n*∑ p ∈ F, radiusCost n A Q F p) ≤
    12*∑ p ∈ F, truncated m n A Q F T p := by
  obtain ⟨frames,hf,hd⟩ := hm
  let d := fun i => ∑ l, ∑ p ∈ F, discrepancy n A Q F p (frames l p) i
  have b := directional_sum s h d _ (reserve_nn _ _ _ _) hd T
  have t := sum_le_sum (s:=univ) fun l _ => sum_le_sum (s:=F) fun p hp =>
    distant_row_bound s h ha hp (hf l p hp) ht
  have e : (∑ l, ∑ p ∈ F, ∑ i ∈ T \ remainderSet, slopeV m n (lensq A Q i) *
      discrepancy n A Q F p (frames l p) i) =
      ∑ i ∈ T \ remainderSet, slopeV m n (lensq A Q i) * d i := by
    simp only [d,mul_sum]
    rw [sum_comm (s:=T \ remainderSet)]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,e] at t
  linarith only [b,t]

theorem distant_of_moments (s : Steep m n) (h : BoxMin m n A Q)
    (hm : ∀ F : Finset E, Apart 0.99 F → MomentBound n A Q F) :
    DistantBound m n A Q := by
  intro F ha
  apply ge_of_tendsto (distant_limit s h F)
  filter_upwards [eventually_covers h.1 F] with T ht
  have t := distant_sum_bound s h ha ht (hm F ha)
  have a := spread_total ha (work_nn n A Q F)
  have b := radius_total n A Q ha
  have w := sum_nonneg (s:=F) (fun p _ => work_nn n A Q F p)
  have z := add_nonneg (sum_nonneg (s:=F) (fun p _ => bad_nn n F p))
    (sum_nonneg (s:=F) (fun p _ => cubic_nn n F p))
  obtain ⟨_,l,r⟩ := tailSlope_bounds s
  unfold truncated reserve weightedWork at t
  linarith only [t,a,mul_le_mul_of_nonneg_left b (gain_pos n).le,w,mul_nonneg (gain_pos n).le z,
    mul_le_mul_of_nonneg_right l w,mul_le_mul_of_nonneg_right r z,
    mul_le_mul_of_nonneg_right (gain_tiny s) w]

theorem of_moments
    (H : ∀ m n A Q, Steep m n → BoxMin m n A Q →
      ∀ F : Finset E, Apart 0.99 F → MomentBound n A Q F) :
    Statement := of_distant_estimate fun _ _ _ _ s h => distant_of_moments s h (H _ _ _ _ s h)

end Mie
