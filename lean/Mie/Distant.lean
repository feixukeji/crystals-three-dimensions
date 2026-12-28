import Mie.TwoStrains

/-! Only the interactions beyond 1.90 remain. The exact normalization
of their two strains follows by subtracting the finite shell sum
from the stationarity equations. -/
noncomputable section
open scoped Classical
open Ground (E)
open Finset Filter Topology
namespace Mie
open Hcp Mie.Star
set_option maxHeartbeats 1200000
variable {m n A Q : ℝ} {F : Finset E} {p : E}

lemma rate_remainder (m n A Q u v : ℝ) :
    ∑ i ∈ remainderSet, loadTerm m n A Q u v i = shellRate m n A Q u v := by
  let U := box.filter (inShell 27 0)
  let T := box.filter (inShell 21 6)
  have hu (i) (hi : i ∈ U) : hor i = 27 ∧ ver i = 0 := (mem_filter.mp hi).2
  have ht (i) (hi : i ∈ T) : hor i = 21 ∧ ver i = 6 := (mem_filter.mp hi).2
  have d : Disjoint U T := disjoint_left.mpr fun i hi hj =>
    (show (27:ℤ) ≠ 21 by decide) ((hu i hi).1.symm.trans (ht i hj).1)
  have hd : Disjoint Hcp.inner (U ∪ T) := by
    rw [disjoint_left]
    intro i hi b
    have hx := (mem_filter.mp hi).2
    rcases mem_union.mp b with b|b
    · obtain ⟨l,u⟩ := hu i b; omega
    · obtain ⟨l,u⟩ := ht i b; omega
  have hU : U.card = 6 ∧ T.card = 12 := counts.2.2.2.2.2.1
  have a (i) (hi : i ∈ U) : loadTerm m n A Q u v i = slopeV m n (3*A)*(3*u) := by
    rw [loadTerm,lensq,rate,(hu i hi).1,(hu i hi).2]; push_cast; ring_nf
  have b (i) (hi : i ∈ T) : loadTerm m n A Q u v i = slopeV m n (2*A+Q)*(2*u+v) := by
    rw [loadTerm,lensq,rate,(ht i hi).1,(ht i hi).2]; push_cast; ring_nf
  rw [remainderSet,sum_union hd,rate_inner,sum_union d,sum_congr rfl a,sum_congr rfl b,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hU.1,hU.2,shellRate]
  push_cast; ring

def distantRow (m n A Q : ℝ) (F : Finset E) (p : E) :=
  if Clear n F p 80 then remote m n F p - (outerRef m n A Q - thirdRef m n A Q) +
    shellRate m n A Q (strainA A F p) (strainQ Q F p) else 0

def linearRef (m n A Q : ℝ) (F : Finset E) (p : E) (i : Index) :=
  term m n (shape A Q) i + loadTerm m n A Q (strainA A F p) (strainQ Q F p) i

theorem distant_limit (s : Steep m n) (h : BoxMin m n A Q) (F : Finset E) :
    Tendsto (fun T : Finset Index =>
      ∑ p ∈ F, if Clear n F p 80 then remote m n F p -
        ∑ i ∈ T \ remainderSet, linearRef m n A Q F p i else 0)
      atTop (𝓝 (∑ p ∈ F, distantRow m n A Q F p)) := by
  apply tendsto_finsetSum
  intro p _
  unfold distantRow
  by_cases hd : Clear n F p 80
  · simp only [hd,ite_true,linearRef,sum_add_distrib]
    have z (u v : ℝ) : Tendsto (fun T : Finset Index => ∑ i ∈ T \ remainderSet, loadTerm m n A Q u v i)
        atTop (𝓝 (-shellRate m n A Q u v)) := by
      have t : Tendsto (fun T : Finset Index => ∑ i ∈ T, loadTerm m n A Q u v i) atTop (𝓝 0) :=
        stress_zero s h u ((3*v-u)/2)
      rw [← zero_sub]
      apply (t.sub_const _).congr'
      filter_upwards [eventually_ge_atTop remainderSet] with T hT
      rw [← rate_remainder,← sum_sdiff hT,add_sub_cancel_right]
    simpa only [sub_add_eq_sub_sub,sub_neg_eq_add] using
      ((outer_limit s h.1).add (z (strainA A F p) (strainQ Q F p))).const_sub (remote m n F p)
  · simp only [hd,ite_false]; exact tendsto_const_nhds

def DistantBound (m n A Q : ℝ) :=
  ∀ F : Finset E, Apart 0.99 F →
    -(480 * ∑ p ∈ F, work n A Q F p) -
      0.99*gain n * ((∑ p ∈ F, bad n F p) + ∑ p ∈ F, cubic n F p) ≤
      ∑ p ∈ F, distantRow m n A Q F p

lemma distant_transfer (s : Steep m n) (h : BoxMin m n A Q) (hp : p ∈ F) :
    let a := slopeV m n (third A Q)
    let c := slopeV m n (2*A+Q)
    distantRow m n A Q F p + (if Clear n F p 80 then bridges F A Q a c p else 0) -
      (if Clear n F p 80 then transferRow F A Q a c p else 0) - 1e-9*costBall n A Q F p ≤
    bulkRow m n A Q F p := by
  by_cases hd : Clear n F p 80
  · have t := two_strains s h hp hd
    simp only [bulkRow,outerRow,distantRow,hd,ite_true]
    linarith only [t]
  · simp only [bulkRow,distantRow,hd,ite_false]
    linarith only [ball_nn n A Q F p]

theorem after_two_strains (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) :
    (∑ p ∈ F, distantRow m n A Q F p) - 13*(∑ p ∈ F, work n A Q F p) -
      0.001*gain n*((∑ p ∈ F, bad n F p) + ∑ p ∈ F, cubic n F p) ≤
      ∑ p ∈ F, bulkRow m n A Q F p := by
  have t := sum_le_sum (s:=F) fun _ hp => distant_transfer s h hp
  obtain ⟨l,_,r⟩ := shell_slopes s h.1
  have u := sum_le_sum (s:=F) fun _ hp => bridge_lower s hp A Q l r
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,bridge_total] at t u
  have d : ∑ p ∈ F, disturbed n F p ≤ 5e6*((∑ p ∈ F, bad n F p) + ∑ p ∈ F, cubic n F p) := by
    rw [← sum_add_distrib]
    exact reorder (fun q => add_nonneg (bad_nn n F q) (cubic_nn n F q))
      (fun q => by linarith only [around_bound ha q (by norm_num : (0:ℝ)≤82)])
  have z := add_nonneg (sum_nonneg (s:=F) (fun q _ => bad_nn n F q))
    (sum_nonneg (s:=F) (fun q _ => cubic_nn n F q))
  have nn := sq_nonneg (lip n)
  linarith only [t,u,ball_total n A Q ha,mul_le_mul_of_nonneg_left d nn,
    mul_le_mul_of_nonneg_left (border_total n ha) nn,mul_le_mul_of_nonneg_right (lip_sq s) z,
    sum_nonneg (s:=F) (fun q _ => work_nn n A Q F q),mul_nonneg (gain_pos n).le z]

theorem DistantBound.bulk (H : DistantBound m n A Q) (s : Steep m n) (h : BoxMin m n A Q) :
    BulkBound m n A Q := by
  intro F ha
  have z := add_nonneg (sum_nonneg (s:=F) (fun q _ => bad_nn n F q))
    (sum_nonneg (s:=F) (fun q _ => cubic_nn n F q))
  linarith only [H F ha,after_two_strains s h ha,mul_nonneg (gain_pos n).le z,
    sum_nonneg (s:=F) (fun q _ => work_nn n A Q F q)]

theorem of_distant_estimate
    (H : ∀ m n A Q, Steep m n → BoxMin m n A Q → DistantBound m n A Q) :
    Statement := of_bulk_estimate fun _ _ _ _ s h => (H _ _ _ _ s h).bulk s h

end Mie
