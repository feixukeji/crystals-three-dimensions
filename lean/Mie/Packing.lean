import Mie.Imports
import Mie.Statement

/-! Ball counting, using disjoint open balls. The volume argument follows
Mathlib's Besicovitch.card_le_of_separated with variable radii. -/
noncomputable section
open scoped Classical ENNReal Function
open Ground Metric MeasureTheory Finset
namespace Mie

def Apart (δ : ℝ) (X : Set E) := X.Pairwise fun x y => δ ≤ dist x y

variable {δ R : ℝ} {F : Finset E} {X Y : Set E}

lemma Apart.mono (h : Apart δ X) (u : Y ⊆ X) : Apart δ Y := Set.Pairwise.mono u h

lemma ball_count (hδ : 0 < δ) (hR : 0 ≤ R) (p : E) (hs : Apart δ F)
    (hr : ∀ q ∈ F, dist p q ≤ R) :
    (F.card : ℝ) * δ^3 ≤ (δ+2*R)^3 := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let r := δ/2
  let ρ := r+R
  have hr' : 0 < r := half_pos hδ
  have hρ : 0 < ρ := add_pos_of_pos_of_nonneg hr' hR
  let A := ⋃ q ∈ F, ball q r
  have hd : Set.Pairwise (F : Set E) (Disjoint on fun q => ball q r) := by
    intro x hx y hy ne
    apply ball_disjoint_ball
    rw [show r+r = δ by unfold r; ring]
    exact hs hx hy ne
  have ha : A ⊆ ball p ρ := by
    refine Set.iUnion₂_subset fun q hq => ball_subset_ball' ?_
    rw [dist_comm]
    exact add_le_add le_rfl (hr q hq)
  have he : (F.card : ℝ≥0∞) * ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal (ρ ^ Module.finrank ℝ E) * μ (ball 0 1) := by
    calc
      _ = μ A := by
        rw [show A = ⋃ q ∈ F, ball q r from rfl,
          measure_biUnion_finset hd (fun _ _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_of_pos _ hr',sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ μ (ball p ρ) := measure_mono ha
      _ = _ := by simp only [μ.addHaar_ball_of_pos _ hρ]
  have h : (F.card : ℝ≥0∞) * ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤
      ENNReal.ofReal (ρ ^ Module.finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).mp he
  have t := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal
    (pow_nonneg hr'.le _),show Module.finrank ℝ E = 3 from finrank_euclideanSpace_fin] at t
  unfold ρ r at t
  linarith

lemma count_near (hδ : 0 < δ) (p : E) (hs : Apart δ F) (hR : 0 ≤ R) :
    ((F.filter fun q => dist p q ≤ R).card : ℝ) * δ^3 ≤ (δ+2*R)^3 :=
  ball_count hδ hR p (hs.mono (filter_subset _ _)) (fun _ h => (mem_filter.mp h).2)

end Mie
