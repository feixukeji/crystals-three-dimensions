import Mie.Well
import Mie.Packing

noncomputable section
open scoped Classical
open Ground Finset
namespace Mie
variable {m n δ R : ℝ} {p q : E} {F : Finset E}

/-- Finite dyadic summation with no cardinality dependence. -/
lemma dyadic12 {k : ℕ} (hk : 12 ≤ k) (hδ : 0 < δ) (hR : δ ≤ R)
    (hs : Apart δ F) (lo : ∀ q ∈ F, R ≤ dist p q) :
    (∑ q ∈ F, 2 / dist p q ^ k) * δ^3 * R^k ≤ 251 * R^3 := by
  have hR' := hδ.trans_le hR
  have ex : ∃ l : ℕ, ∀ q ∈ F, dist p q < 2^l * R := by
    by_cases he : F.Nonempty
    · obtain ⟨q,hq,h⟩ := exists_max_image F (dist p) he
      obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (dist p q / R) (by norm_num : (1:ℝ) < 2)
      exact ⟨l,fun y hy => (h _ hy).trans_lt ((div_lt_iff₀ hR').mp hl)⟩
    · exact ⟨0,fun q hq => (he ⟨_,hq⟩).elim⟩
  obtain ⟨l,hu⟩ := ex
  induction l generalizing R F with
  | zero =>
    have e : F = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      (lo q hq).not_gt (by simpa using hu q hq)
    rw [e,sum_empty,zero_mul,zero_mul]; positivity
  | succ l ih =>
    let A := F.filter (fun q => dist p q ≤ 2*R)
    let B := F.filter (fun q => ¬dist p q ≤ 2*R)
    have ba : (A.card : ℝ) * δ^3 ≤ 125 * R^3 := by
      apply (count_near hδ p hs (show 0 ≤ 2*R by positivity)).trans
      calc
        _ ≤ (5*R)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = _ := by ring
    have sa : (∑ q ∈ A, 2 / dist p q ^ k) * δ^3 * R^k ≤ 250 * R^3 := by
      have ht : (∑ q ∈ A, 2 / dist p q ^ k) * R^k ≤ (A.card:ℝ) * 2 := by
        rw [sum_mul,← nsmul_eq_mul,← sum_const]
        apply sum_le_sum
        intro q hq
        have ht := lo q (mem_filter.mp hq).1
        rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos (hR'.trans_le ht) k)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR'.le ht _) (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right ht (pow_pos hδ 3).le,ba]
    have aux := ih (R := 2*R) (F := B) (by linarith) (hs.mono (filter_subset _ _))
      (fun _ hq => (lt_of_not_ge (mem_filter.mp hq).2).le) (by linarith)
      (fun q hq => by rw [← mul_assoc,← pow_succ]; exact hu q (mem_filter.mp hq).1)
    rw [mul_pow] at aux
    have sb : (∑ q ∈ B, 2 / dist p q ^ k) * δ^3 * R^k ≤ R^3 := by
      apply le_of_mul_le_mul_left _ (pow_pos (by norm_num : (0:ℝ) < 2) k)
      have hc : (2008:ℝ) ≤ 2^k := (show (2008:ℝ) ≤ 2^12 by norm_num).trans
        (pow_le_pow_right₀ (by norm_num) hk)
      linarith only [aux,mul_le_mul_of_nonneg_right hc (pow_pos hR' 3).le]
    rw [← sum_filter_add_sum_filter_not F (fun q => dist p q ≤ 2*R),add_mul,add_mul]
    exact (add_le_add sa sb).trans_eq (by ring)

end Mie
