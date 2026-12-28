import Mie.Fringe
import Mie.Main

/-! Reduction to the centered interaction beyond the second shell.
The remaining sum is supported entirely on HCP interiors. -/
noncomputable section
open scoped Classical
open Ground (E)
open Finset
namespace Mie
open Hcp
set_option maxHeartbeats 1400000
variable {m n A Q : ℝ} {F : Finset E} {p : E}

def bulkRow (m n A Q : ℝ) (F : Finset E) (p : E) :=
  if Clear n F p 80 then response m n A Q F p + outerRow m n F p - outerRef m n A Q else 0

def BulkBound (m n A Q : ℝ) :=
  ∀ F : Finset E, Apart 0.99 F →
    -(500 * ∑ p ∈ F, work n A Q F p) -
      gain n * ((∑ p ∈ F, bad n F p) + ∑ p ∈ F, cubic n F p) ≤
      ∑ p ∈ F, bulkRow m n A Q F p

lemma remaining_row (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (hp : p ∈ F) :
    outerRef m n A Q + bulkRow m n A Q F p + 1.98*gain n*cubic n F p -
      (0.01*lip n^2 + 4e-8*gain n)*border n F p - costBall n A Q F p ≤
    outerRow m n F p + bulkResponse m n A Q F p := by
  by_cases hc : Clear n F p 80
  · have e := hc.2 p (mem_filter.mpr ⟨hp,by norm_num⟩)
    rw [bulkRow,bulkResponse,border,ite_eq_left hc,ite_eq_left hc,ite_eq_left hc,e]
    linarith only [ball_nn n A Q F p]
  · rw [bulkRow,bulkResponse,border,ite_eq_right hc,ite_eq_right hc,ite_eq_right hc]
    linarith only [fringe s h ha hp hc]

lemma combine_row (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (hp : p ∈ F) :
    2*e m n (shape A Q) - 6*W m n (A+Q) +
    bulkRow m n A Q F p + 900*work n A Q F p +
    2.9e-9*bad n F p + 1.98*gain n*cubic n F p -
    (0.11*lip n^2 + 4e-8*gain n)*border n F p - costBall n A Q F p ≤
    comparisonRow m n F p - secondRow m n F p + slopeV m n (A+Q)*radialRow n F p (A+Q) := by
  have u := remaining_row s h ha hp
  unfold outerRef outerRow at u
  unfold comparisonRow
  linarith only [u,first_row s h hp]

/-- All first- and second-shell terms and every shallow interaction
are accounted for, with a uniform positive reserve. -/
theorem before_bulk (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) :
    2*e m n (shape A Q)*F.card + 750*(∑ p ∈ F, work n A Q F p) +
    2.8e-9*(∑ p ∈ F, bad n F p) + 1.77*gain n*(∑ p ∈ F, cubic n F p) +
      ∑ p ∈ F, bulkRow m n A Q F p ≤ 2*energy m n F := by
  have t := sum_le_sum (s := F) fun _ hp => combine_row s h ha hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at t
  have b := sum_nonneg (s := F) fun p _ => bad_nn n F p
  have c := sum_nonneg (s := F) fun p _ => cubic_nn n F p
  have w := sum_nonneg (s := F) fun p _ => work_nn n A Q F p
  have z := sum_nonneg (s := F) fun p _ => border_nn n F p
  have u := mul_le_mul_of_nonneg_left (border_total n ha) (gain_pos n).le
  have v := mul_le_mul_of_nonneg_right (lip_sq s) z
  have e := mul_le_mul_of_nonneg_right (gain_tiny s) b
  have f := mul_nonneg (gain_pos n).le c
  linarith only [t,b,w,u,v,e,f,ball_total n A Q ha,second_global s h ha,comparison_bound Ground.l12 s ha]

theorem BulkBound.estimate (H : BulkBound m n A Q) (s : Steep m n) (h : BoxMin m n A Q)
    (ha : Apart 0.99 F) :
    e m n (shape A Q)*F.card + 100*(∑ p ∈ F, work n A Q F p) +
    1e-9*(∑ p ∈ F, bad n F p) + 0.38*gain n*(∑ p ∈ F, cubic n F p) ≤ energy m n F := by
  have b := sum_nonneg (s := F) fun p _ => bad_nn n F p
  have c := sum_nonneg (s := F) fun p _ => cubic_nn n F p
  have w := sum_nonneg (s := F) fun p _ => work_nn n A Q F p
  linarith only [H F ha,before_bulk s h ha,b,w,mul_le_mul_of_nonneg_right (gain_tiny s) b,
    mul_nonneg (gain_pos n).le c]

theorem BulkBound.quantitative (H : BulkBound m n A Q) (s : Steep m n) (h : BoxMin m n A Q)
    (ha : Apart 0.99 F) :
    e m n (shape A Q) * F.card + 0.38*gain n * ∑ p ∈ F, defect n (shape A Q) F p ≤ energy m n F := by
  have b := sum_nonneg (s := F) fun p _ => bad_nn n F p
  have w := sum_nonneg (s := F) fun p _ => work_nn n A Q F p
  have u := sum_le_sum (s := F) fun _ hp => work_defect (n := n) h.1 hp
  rw [sum_add_distrib,sum_add_distrib] at u
  linarith only [H.estimate s h ha,b,w,mul_le_mul_of_nonneg_left u (gain_pos n).le,
    mul_le_mul_of_nonneg_right (gain_tiny s) b,mul_le_mul_of_nonneg_right (gain_tiny s) w]

theorem BulkBound.defect (H : BulkBound m n A Q) (s : Steep m n) (h : BoxMin m n A Q) :
    DefectBound m n (shape A Q) :=
  ⟨0.38*gain n,mul_pos (by norm_num) (gain_pos n),fun _ ha => H.quantitative s h ha⟩

theorem defect_of_bulk
    (H : ∀ m n A Q, Steep m n → BoxMin m n A Q → BulkBound m n A Q)
    (s : Steep m n) : ∃ x, (∀ y, e m n x ≤ e m n y) ∧ DefectBound m n x := by
  obtain ⟨x,hx,_⟩ := relaxation s
  obtain ⟨A,Q,h,rfl⟩ := low_enclosed Ground.l12 s ((hx 0).trans (ideal_upper s).le)
  have hm : BoxMin m n A Q := ⟨h,fun _ _ _ => hx _⟩
  exact ⟨_,hx,(H _ _ _ _ s hm).defect s hm⟩

theorem of_bulk_estimate
    (H : ∀ m n A Q, Steep m n → BoxMin m n A Q → BulkBound m n A Q) :
    Statement := of_defect_estimate fun _ _ s => (defect_of_bulk H s).imp fun _ h => h.2

end Mie
