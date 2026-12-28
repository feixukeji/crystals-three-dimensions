import Mie.Outer
import Mie.FirstRow

/-! Price the remaining shells at sites with a bad or cubic neighbour
within radius 80. Here a small error per site can be absorbed. -/
noncomputable section
open scoped Classical
open Ground (E)
open Finset Real
namespace Mie
open Hcp
set_option maxHeartbeats 950000
variable {m n A Q r : ℝ} {F : Finset E} {p : E}

lemma scaled_pair (s : Steep m n) (hr : 1.90 ≤ r) :
    -(1e-11*1.90^101*gain n)*(2/r^100) ≤ V m n r := by
  have e := scale_comparison s (r := 1.90^2) (c := 2e-11)
    (by norm_num) (by norm_num) (by norm_num)
  have k : ((1.90:ℝ)^2)^(-(n/2)) = 1.90^(-n) := by
    rw [← rpow_two,← rpow_mul (by norm_num : (0:ℝ) ≤ 1.90)]; ring_nf
  rw [k] at e
  have h := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (by norm_num) hr (by linarith [s.2.1] : 101-n ≤ 0)) s.npos.le
  have t {x : ℝ} (hx : 0 < x) : x^(101-n) = x*x^(-n)*x^100 := by
    rw [← rpow_natCast x 100]
    conv_rhs => lhs; lhs; rw [← rpow_one x]
    rw [← rpow_add hx,← rpow_add hx]; push_cast; ring_nf
  have h₀ : 0 < r := by linarith
  rw [t h₀,t (by norm_num)] at h
  apply le_trans _ (attractive_lower s (by linarith))
  rw [← mul_div_assoc,div_le_iff₀ (pow_pos h₀ _)]
  linarith only [e,h]

lemma scaled_tail (s : Steep m n) (ha : Apart 0.99 F) {R : ℝ} (hr : 1.90 ≤ R)
    (lo : ∀ q ∈ F, R ≤ dist p q) :
    -4e-8 * gain n * (1.90/R)^97 ≤ ∑ q ∈ F, V m n (dist p q) := by
  have hu := dyadic le_rfl (by norm_num) (by linarith) ha lo
  have hv := sum_le_sum (s := F) fun q hq => scaled_pair s (hr.trans (lo q hq))
  rw [← mul_sum] at hv
  apply le_trans _ hv
  have r₀ : 0 < R := by linarith
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos r₀ _)]
  apply le_of_mul_le_mul_right _ (pow_pos r₀ 3)
  linarith only [mul_le_mul_of_nonneg_left hu (gain_pos n).le,
    mul_nonneg (gain_pos n).le (pow_pos r₀ 3).le]

lemma remote_sharp (s : Steep m n) (ha : Apart 0.99 F) (p : E) :
    -4e-8*gain n ≤ remote m n F p := by
  rw [remote]
  split
  · rw [← sum_filter]
    have t := scaled_tail s (p := p) (F := F.filter fun y => 1.90 < dist p y)
      (ha.mono (filter_subset _ _)) (le_refl (1.90:ℝ)) (fun _ hy => (mem_filter.mp hy).2.le)
    simpa only [div_self (by norm_num : (1.90:ℝ) ≠ 0),one_pow,mul_one] using t
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (gain_pos _).le

theorem fringe (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (hp : p ∈ F) (hn : ¬ Clear n F p 80) :
    outerRef m n A Q + 1.98*gain n*cubic n F p -
       (0.01*lip n^2 + 4e-8*gain n) - costBall n A Q F p ≤ outerRow m n F p := by
  unfold outerRow
  have b := remote_sharp s ha p
  by_cases hd : Deep n F p 15
  · obtain ⟨ε,ht,hl,hb,_⟩ := shallow_fit s h (hd.restrict p (by norm_num)) hn
    have sel : ∃ f : Star.Fan F p, (if f.h then (0:ℝ) else 1.98*gain n) =
        1.98*gain n*cubic n F p := by
      by_cases e : ∃ f : Star.Fan F p, f.h = false
      · obtain ⟨f,hf⟩ := e
        exact ⟨f,by rw [cubic,ite_eq_left (And.intro hd (show ∃ g : Star.Fan F p, g.h = false from ⟨f,hf⟩)),hf]; simp⟩
      obtain ⟨f⟩ := (hd.restrict p (r := 3) (by norm_num)).fan Ground.l12 s hp
      have hf := Bool.eq_true_of_not_eq_false (show f.h ≠ false from fun t => e ⟨f,t⟩)
      exact ⟨f,by simp [cubic,e,hf]⟩
    obtain ⟨f,hf⟩ := sel
    have e := f.higher_advantage s hp hd ht hl
    rw [hf] at e
    linarith only [b,hb,e,outer_upper s h,sq_nonneg (ε/2-0.024*lip n),sq_nonneg (lip n)]
  · simp only [cellTerms,secondRow,cubic,hd,ite_false,false_and]
    linarith only [b,outer_neg s h,sq_nonneg (lip n),ball_nn n A Q F p]

end Mie
