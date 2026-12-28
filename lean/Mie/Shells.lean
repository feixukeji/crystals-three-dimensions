import Mie.Labels
import Mie.Well
noncomputable section
open scoped Classical
open Ground Finset Filter Topology
namespace Mie.Hcp
variable {m n : ℝ}

def box : Finset Index := univ ×ˢ cube 2

lemma small_index (i : Index) (h : hor i + ver i < 33) : i ∈ box := by
  have hp : 0 ≤ parity i ∧ parity i ≤ 1 := by unfold parity; split <;> norm_num
  let x := 3*i.2.1+parity i
  let y := 3*i.2.2.1+parity i
  have hx : x^2+x*y+y^2 < 33 := by
    change hor i < 33
    linarith [ver_nn i]
  have b (j : ℤ) (hj : 3*(3*j+parity i)^2 < 132) : -2 ≤ j ∧ j ≤ 2 := by
    have : -7 < 3*j+parity i ∧ 3*j+parity i < 7 := by
      constructor <;> by_contra! h' <;> nlinarith
    omega
  have k : 6*(2*i.2.2.2+parity i)^2 < 33 := by change ver i < 33; linarith [hor_nn i]
  have l : -3 < 2*i.2.2.2+parity i ∧ 2*i.2.2.2+parity i < 3 := by
    constructor <;> by_contra! h' <;> nlinarith
  rw [box,mem_product,mem_cube]
  norm_num
  exact ⟨b _ (by change 3*x^2 < 132; nlinarith [sq_nonneg (x+2*y)]),
    b _ (by change 3*y^2 < 132; nlinarith [sq_nonneg (2*x+y)]),by omega⟩

def inner : Finset Index := box.filter fun i => hor i + ver i < 27
def inShell (h v : ℤ) (i : Index) := hor i = h ∧ ver i = v
instance (h v : ℤ) (i : Index) : Decidable (inShell h v i) := by
  unfold inShell; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma counts :
    (∀ i ∈ inner, inShell 0 0 i ∨ inShell 9 0 i ∨ inShell 3 6 i ∨
      inShell 12 6 i ∨ inShell 0 24 i) ∧
    (inner.filter (inShell 9 0)).card = 6 ∧
    (inner.filter (inShell 3 6)).card = 6 ∧
    (inner.filter (inShell 12 6)).card = 6 ∧
    (inner.filter (inShell 0 24)).card = 2 ∧
    ((box.filter (inShell 27 0)).card = 6 ∧ (box.filter (inShell 21 6)).card = 12) ∧
    ∀ i ∈ box, 27 ≤ hor i + ver i → hor i + ver i < 33 →
      inShell 27 0 i ∨ inShell 21 6 i := by decide +kernel

lemma outside (i : Index) (hi : i ∉ inner) : 27 ≤ hor i + ver i := by
  by_contra! h
  exact hi (mem_filter.mpr ⟨small_index i (by omega),h⟩)

def atShell (m n : ℝ) (x : Shape) (h v : ℤ) :=
  V m n (Real.sqrt ((a x ^ 2 * h + b x ^ 2 * v)/9))

lemma on_shell (m n : ℝ) (x : Shape) {i : Index} {h v : ℤ} (hi : inShell h v i) :
    term m n x i = atShell m n x h v := by
  unfold term atShell
  rw [← hi.1,← hi.2,← norm_sq, mul_div_cancel_left₀ _ (by norm_num : (9:ℝ) ≠ 0),
    Real.sqrt_sq (norm_nonneg _)]

def shellSum (m n : ℝ) (x : Shape) :=
  6 * atShell m n x 9 0 + 6 * atShell m n x 3 6 +
  6 * atShell m n x 12 6 + 2 * atShell m n x 0 24

lemma inner_sum (s : Steep m n) (x : Shape) :
    ∑ i ∈ inner, term m n x i = shellSum m n x := by
  have h₀ : atShell m n x 0 0 = 0 := by
    simp [atShell,V,Real.zero_rpow (neg_ne_zero.mpr s.mpos.ne'),
      Real.zero_rpow (neg_ne_zero.mpr s.npos.ne')]
  obtain ⟨h,c₁,c₂,c₃,c₄,_⟩ := counts
  have ht (i) (hi : i ∈ inner) : term m n x i =
      (if inShell 9 0 i then atShell m n x 9 0 else 0) +
      (if inShell 3 6 i then atShell m n x 3 6 else 0) +
      (if inShell 12 6 i then atShell m n x 12 6 else 0) +
      (if inShell 0 24 i then atShell m n x 0 24 else 0) := by
    rcases h i hi with u|u|u|u|u <;> rw [on_shell m n x u] <;>
      simp [inShell,u.1,u.2,h₀]
  rw [sum_congr rfl ht]
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,c₁,c₂,c₃,c₄,shellSum]
  norm_num

lemma outside_ideal (i : Index) (hi : i ∉ inner) : 3 ≤ ‖point 0 i‖^2 := by
  have he : (27:ℝ) ≤ hor i + (ver i : ℝ) := by exact_mod_cast outside i hi
  linarith only [he,ideal_sq i]

theorem ideal_upper (s : Steep m n) : e m n 0 < -6 := by
  have h : 2*e m n 0 ≤ shellSum m n 0 := by
    apply le_of_tendsto (series s 0)
    filter_upwards [eventually_ge_atTop inner] with F hF
    rw [← inner_sum s]
    apply sum_le_sum_of_subset_of_nonpos hF
    intro i _ hi
    have h₁ : 1 ≤ ‖point 0 i‖ := by nlinarith [outside_ideal i hi,norm_nonneg (point 0 i)]
    exact (attraction s h₁).trans (neg_nonpos.mpr (Real.rpow_nonneg (norm_nonneg _) _))
  have h₁ : atShell m n 0 9 0 = -1 := by norm_num [atShell,a,b,V_one s]
  have h₂ : atShell m n 0 3 6 = -1 := by norm_num [atShell,a,b,V_one s]
  have neg {r : ℝ} (hr : 1 ≤ r) : V m n (Real.sqrt r) < 0 := by
    have ht : 1 ≤ Real.sqrt r := by
      nlinarith [Real.sq_sqrt (zero_le_one.trans hr),Real.sqrt_nonneg r]
    exact (attraction s ht).trans_lt (neg_neg_of_pos (Real.rpow_pos_of_pos
      (zero_lt_one.trans_le ht) _))
  have h₃ : atShell m n 0 12 6 < 0 := neg (by norm_num [a,b])
  have h₄ : atShell m n 0 0 24 < 0 := neg (by norm_num [a,b])
  unfold shellSum at h
  linarith
end Mie.Hcp
