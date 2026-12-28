import Mie.Advantage
import Mie.Balance
import Mie.Relax
import Mie.Cuts

/-! Explicit finite bound through the first stacking-dependent term.
The error is proportional to the number of particles, not defects. -/
noncomputable section
open scoped Classical
open Ground (E)
open Finset Filter Topology
namespace Mie
open Hcp
variable {m n : ℝ} {F : Finset E} {p : E}
set_option maxHeartbeats 800000

lemma reference_upper (s : Steep m n) : 2*e m n 0 ≤ -12 + reference m n := by
  let U := box.filter (inShell 27 0)
  let T := box.filter (inShell 21 6)
  have hu (i) (hi : i ∈ U) : hor i = 27 ∧ ver i = 0 := (mem_filter.mp hi).2
  have ht (i) (hi : i ∈ T) : hor i = 21 ∧ ver i = 6 := (mem_filter.mp hi).2
  have d : Disjoint U T := disjoint_left.mpr fun i hi hj =>
    (show (27:ℤ) ≠ 21 by decide) ((hu i hi).1.symm.trans (ht i hj).1)
  have hd : Disjoint Hcp.inner (U ∪ T) := by
    rw [disjoint_left]
    intro i hi h
    have hx := (mem_filter.mp hi).2
    rcases mem_union.mp h with h|h
    · obtain ⟨l,u⟩ := hu i h; omega
    · obtain ⟨l,u⟩ := ht i h; omega
  have hU : U.card = 6 ∧ T.card = 12 := counts.2.2.2.2.2.1
  have ht' (i) (hi : i ∈ U ∪ T) : term m n 0 i = W m n 3 := by
    rw [W_eq _ _ (by norm_num)]
    rcases mem_union.mp hi with h|h
    · rw [on_shell m n 0 (hu i h)]; norm_num [atShell,a,b]
    · rw [on_shell m n 0 (ht i h)]; norm_num [atShell,a,b]
  have hi := shells s ideal_box
  rw [shape_unit] at hi
  apply le_of_tendsto (series s 0)
  filter_upwards [eventually_ge_atTop (Hcp.inner ∪ (U ∪ T))] with A hA
  apply le_trans (sum_le_sum_of_subset_of_nonpos hA (f := term m n 0) ?_)
  · rw [sum_union hd,hi,sum_congr rfl ht',sum_const,nsmul_eq_mul,card_union_of_disjoint d,
      hU.1,hU.2,firstSum,W_eq m n (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one,V_one s,
      show 1+1 = (2:ℝ) by norm_num,show third 1 1 = 8/3 by unfold third; ring,reference]
    push_cast; exact le_of_eq (by ring)
  · intro i _ h
    have he := outside_ideal i (fun hi => h (mem_union_left _ hi))
    have hr : 1 ≤ ‖point 0 i‖ := by nlinarith [norm_nonneg (point 0 i)]
    exact (attraction s hr).trans (neg_nonpos.mpr (Real.rpow_nonneg (norm_nonneg _) _))

def floorValue (m n : ℝ) := e m n 0 - 0.000016*gain n

def comparisonRow (m n : ℝ) (F : Finset E) (p : E) :=
  -12 + loss m n F p - 0.901 * badLoss m n F p + 2.9e-9 * bad n F p +
    cellTerms m n F p + remote m n F p

lemma comparison_bound (H : Ground.L12) (s : Steep m n) (ha : Apart 0.99 F) :
    ∑ p ∈ F, comparisonRow m n F p ≤ 2 * energy m n F := by
  apply le_trans _ (balance H s ha)
  simp only [comparisonRow,siteBudget,sum_add_distrib]
  linarith only [distribute_tail H s F]

lemma local_floor (H : Ground.L12) (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F) :
    2*floorValue m n + 0.099*loss m n F p + 2.9e-9*bad n F p +
      1.98*gain n*cubic n F p ≤ comparisonRow m n F p + 0.0005*strain m n F p := by
  have hv : badLoss m n F p ≤ loss m n F p := by
    rw [badLoss,bad]
    split <;> simp [loss_nn s F p]
  rw [floorValue,comparisonRow]
  linarith only [reference_upper s,price H s ha hp,hv,gain_pos n]

theorem selection (H : Ground.L12) (s : Steep m n) (ha : Apart 0.99 F) :
    floorValue m n * F.card +
      0.015 * (∑ p ∈ F, loss m n F p) + 1.4e-9 * (∑ p ∈ F, bad n F p) +
      0.99 * gain n * (∑ p ∈ F, cubic n F p) ≤ energy m n F := by
  have h := sum_le_sum (s := F) (fun _ hp => local_floor H s ha hp)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  have b : (∑ p ∈ F, strain m n F p) ≤ 130 * ∑ p ∈ F, loss m n F p :=
    reorder (loss_nn s F) (fun q => by linarith only [around_bound ha q (by norm_num : (0:ℝ)≤2)])
  have u := sum_nonneg (s := F) (fun p _ => bad_nn n F p)
  have v := sum_nonneg (s := F) (fun p _ => loss_nn s F p)
  linarith only [h,b,u,v,comparison_bound H s ha]

theorem lower (H : Ground.L12) (s : Steep m n) : FiniteBound m n (floorValue m n) := by
  apply SeparatedBound.finite _ s
  intro F _ ha
  have u := sum_nonneg (s := F) (fun p _ => bad_nn n F p)
  have v := sum_nonneg (s := F) (fun p _ => loss_nn s F p)
  have w := sum_nonneg (s := F) (fun p _ => cubic_nn n F p)
  linarith only [selection H s ha,u,v,mul_nonneg (gain_pos n).le w]
end Mie
