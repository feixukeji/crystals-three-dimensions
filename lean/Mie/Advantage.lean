import Mie.CellBounds
import Mie.Remote

/-! Comparison at the ideal scale. The positive term for each cubic
site is measured in units of the two-layer return. -/
noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset Real
namespace Mie
open Hcp
variable {F : Finset E} {p : E} {m n ε : ℝ}

def reference (m n : ℝ) := 6*W m n 2 + 2*W m n (8/3) + 18*W m n 3

def cubic (n : ℝ) (F : Finset E) (p : E) : ℝ :=
  if Deep n F p 15 ∧ ∃ f : Star.Fan F p, f.h = false then 1 else 0

def strain (m n : ℝ) (F : Finset E) (p : E) := ∑ y ∈ around F p 2, loss m n F y

lemma cubic_nn (n : ℝ) (F : Finset E) (p : E) : 0 ≤ cubic n F p := by
  unfold cubic; split <;> norm_num

lemma strain_nn (s : Steep m n) (F : Finset E) (p : E) : 0 ≤ strain m n F p :=
  sum_nonneg (fun y _ => loss_nn s F y)

lemma local_error_bound (s : Steep m n) (ha : Apart 0.99 F) (hd : Deep n F p 15) :
    ∃ ε, (0 ≤ ε ∧ ε ≤ 0.000001) ∧ LocalError ε F p ∧ 600*ε^2 ≤ strain m n F p := by
  let w := √(strain m n F p/600)
  have hw : 600*w^2 = strain m n F p := by
    unfold w
    rw [sq_sqrt (div_nonneg (strain_nn s _ _) (by norm_num))]; ring
  have h₀ := sqrt_nonneg (strain m n F p/600)
  have h₁ := delta_bounds s
  have hm : 0 ≤ min (δ n) w := le_min h₁.1.le h₀
  refine ⟨min (δ n) w,⟨hm,(min_le_left _ _).trans h₁.2⟩,?_,?_⟩
  · intro y hy z hz
    obtain ⟨hy',hR⟩ := mem_filter.mp hy
    have g := (hd.restrict p (r := 5) (by norm_num)).local_error
    refine le_min (g y hy z hz) ?_
    have h₂ : loss m n F y ≤ strain m n F p :=
      single_le_sum (fun q _ => loss_nn s F q) hy
    have h₃ := (bond_loss s (first_dist ha hy' hz) (first_mem.mp hz).2).1.trans (loss_edge s hz)
    apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ w from h₀)).mp
    rw [sq_abs]
    linarith only [hw,h₂,h₃]
  · linarith only [hw,pow_le_pow_left₀ hm (min_le_right (δ n) w) 2]

lemma square_cost (s : Steep m n) (he : 600*ε^2 ≤ strain m n F p) :
    74 * lip n * ε ≤ 0.0005*strain m n F p + 0.00003*gain n := by
  linarith only [sq_nonneg (3*ε-370*lip n),lip_sq s,he,gain_pos n]

lemma ideal_advantage (s : Steep m n) (hl : 0 ≤ ε) (h : Bool) :
    reference m n + (if h then 0 else 1.98*gain n) - 74*lip n*ε ≤
      ∑ ij : I × I, allowance m n ε (D h ij.1 ij.2) := by
  obtain ⟨_,c₂,c₃,c₄,_⟩ := shell_counts h
  unfold orderedShell at c₂ c₃ c₄
  simp only [allowance,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,c₂,c₃,c₄,reference]
  have hp := mul_nonneg (lip_nn n) hl
  cases h <;> norm_num <;> linarith only [hp,three_lower s,return_upper s,gain_pos n]

lemma reference_neg (s : Steep m n) : reference m n ≤ 0 := by
  have a (r : ℝ) (hr : 1 ≤ r) : W m n r ≤ 0 := by
    rw [W_eq m n (by linarith)]
    have ht : 1 ≤ √r := by nlinarith [sqrt_nonneg r,sq_sqrt (zero_le_one.trans hr)]
    exact (attraction s ht).trans (neg_nonpos.mpr (rpow_nonneg (sqrt_nonneg _) _))
  unfold reference
  linarith [a 2 (by norm_num),a (8/3) (by norm_num),a 3 (by norm_num)]

theorem price (H : Ground.L12) (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F) :
    reference m n + 1.98*gain n*cubic n F p - 0.000031*gain n ≤
      cellTerms m n F p + remote m n F p + 0.0005*strain m n F p := by
  have hr := remote_floor s ha p
  have ht := gain_pos n
  by_cases hd : Deep n F p 15
  · obtain ⟨ε,he,hl,hu⟩ := local_error_bound s ha hd
    have hq := square_cost s hu
    have step (f : Star.Fan F p) := (ideal_advantage s he.1 f.h).trans (f.table H s hp hd he hl)
    by_cases hc : ∃ f : Star.Fan F p, f.h = false
    · rw [cubic,ite_eq_left (And.intro hd hc)]
      obtain ⟨f,hf⟩ := hc
      have t := step f
      rw [hf] at t
      norm_num at t
      linarith only [hr,hq,t]
    · obtain ⟨f⟩ := (hd.restrict p (r := 3) (by norm_num)).fan H s hp
      have hf : f.h = true := Bool.eq_true_of_not_eq_false (fun h => hc ⟨f,h⟩)
      have t := step f
      simp only [hf,ite_true] at t
      rw [cubic,ite_eq_right (fun h => hc h.2)]
      linarith only [hr,hq,t]
  · simp only [cubic,hd,false_and,ite_false,cellTerms]
    linarith only [hr,ht,strain_nn s F p,reference_neg s]
end Mie
