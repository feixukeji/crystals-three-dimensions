import Mie.Annuli

noncomputable section
open scoped Classical
open Ground Finset
namespace Mie
variable {m n δ R : ℝ} {p q : E} {F : Finset E}

/-- Finite dyadic summation with no cardinality dependence. -/
lemma dyadic {k : ℕ} (hk : 100 ≤ k) (hδ : 0 < δ) (hR : δ ≤ R)
    (hs : Apart δ F) (lo : ∀ q ∈ F, R ≤ dist p q) :
    (∑ q ∈ F, 2 / dist p q ^ k) * δ^3 * R^k ≤ 251 * R^3 :=
  dyadic12 (le_trans (by decide : 12 ≤ 100) hk) hδ hR hs lo

lemma field (s : Steep m n) (hδ : 0 < δ) (hd : δ ≤ 1) (hs : Apart δ F) (p : E) :
    -34 ≤ (∑ q ∈ F, pair m n p q) * δ^3 := by
  let A := F.filter (fun q => dist p q ≤ 1.1)
  let B := F.filter (fun q => ¬dist p q ≤ 1.1)
  have ba : (A.card : ℝ) * δ^3 ≤ 33 := by
    apply (count_near hδ p hs (show (0:ℝ) ≤ 1.1 by norm_num)).trans
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ δ + 2*1.1)
      (show δ+2*1.1 ≤ 3.2 by linarith) 3).trans (by norm_num)
  have sa : -33 ≤ (∑ q ∈ A, pair m n p q) * δ^3 := by
    have h : ∑ _q ∈ A, (-1:ℝ) ≤ ∑ q ∈ A, pair m n p q := by
      apply sum_le_sum
      intro q _
      rw [pair]; split
      · norm_num
      · exact well s (dist_pos.mpr (by assumption))
    rw [sum_const,nsmul_eq_mul] at h
    linarith only [ba,mul_le_mul_of_nonneg_right h (pow_pos hδ 3).le]
  have lo (q) (hq : q ∈ B) : 1.1 ≤ dist p q := (lt_of_not_ge (mem_filter.mp hq).2).le
  have t := dyadic le_rfl hδ (show δ ≤ 1.1 by linarith) (hs.mono (show (B:Set E) ⊆ F
    from filter_subset _ _)) lo
  have sb : -1 ≤ (∑ q ∈ B, pair m n p q) * δ^3 := by
    have h : ∑ q ∈ B, -(2 / dist p q ^ 100) ≤ ∑ q ∈ B, pair m n p q := by
      apply sum_le_sum
      intro q hq
      rw [pair_eq s,← neg_div]
      exact far s (by linarith [lo q hq])
    rw [sum_neg_distrib] at h
    linarith only [t,mul_le_mul_of_nonneg_right h (pow_pos hδ 3).le]
  rw [← sum_filter_add_sum_filter_not F (fun q => dist p q ≤ 1.1),add_mul]
  exact (show (-34:ℝ) = -33 + -1 by norm_num).le.trans (add_le_add sa sb)
end Mie
