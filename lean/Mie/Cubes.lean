import Mie.Imports
import Ground.Lattice

/-! Correlation weights for translating a box of integer period indices. -/
noncomputable section
open scoped Classical
open Ground Finset Filter Topology
namespace Mie

lemma cube_size (k : ℕ) : ((cube k).card : ℝ) = (2*k+1:ℝ)^3 := by
  simp only [cube,card_product,Int.card_Icc]
  rw [show ((k:ℤ)+1- -k).toNat = 2*k+1 by omega]
  push_cast
  ring

lemma cube_pos (k : ℕ) : (0:ℝ) < (cube k).card := by rw [cube_size]; positivity

lemma cube_exhaust (j : Idx) : ∃ r, j ∈ cube r := by
  refine ⟨j.1.natAbs + j.2.1.natAbs + j.2.2.natAbs, ?_⟩
  rw [mem_cube]; omega

lemma cube_add {i j : Idx} {k r : ℕ} (hi : i ∈ cube k) (hj : j ∈ cube r) :
    i+j ∈ cube (k+r) := by
  simp only [mem_cube,Prod.fst_add,Prod.snd_add] at *
  omega

def innerBox (k r : ℕ) := cube (k-r)

lemma proportion (r : ℕ) :
    Tendsto (fun k => ((innerBox k r).card : ℝ) / (cube k).card) atTop (𝓝 1) := by
  have u := (tendsto_add_mul_div_add_mul_atTop_nhds (1-2*(r:ℝ)) 1 2
    (d := 2) (by norm_num)).pow 3
  norm_num only [div_self (by norm_num : (2:ℝ) ≠ 0),one_pow] at u
  refine u.congr' ?_
  filter_upwards [eventually_ge_atTop r] with k hk
  rw [innerBox,cube_size,cube_size,Nat.cast_sub hk,div_pow]
  ring

def overlap (k : ℕ) (j : Idx) : Finset Idx :=
  (cube k).filter fun i => i+j ∈ cube k

def weight (k : ℕ) (j : Idx) : ℝ := (overlap k j).card / ((cube k).card : ℝ)

lemma weight_bounds (k : ℕ) (j : Idx) : 0 ≤ weight k j ∧ weight k j ≤ 1 := by
  unfold weight
  refine ⟨by positivity, (div_le_one (cube_pos k)).mpr ?_⟩
  exact_mod_cast (card_filter_le (cube k) (fun i => i+j ∈ cube k))

lemma weight_tends (j : Idx) : Tendsto (fun k => weight k j) atTop (𝓝 1) := by
  obtain ⟨r,hr⟩ := cube_exhaust j
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (proportion r) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop r] with k hk
    apply div_le_div_of_nonneg_right _ (cube_pos k).le
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    have h := cube_add (show i ∈ cube (k-r) from hi) hr
    rw [Nat.sub_add_cancel hk] at h
    refine mem_filter.mpr ⟨?_,h⟩
    rw [innerBox,mem_cube] at hi
    rw [mem_cube]; omega
  · exact Eventually.of_forall fun k => (weight_bounds k j).2

private lemma cube_diff {i j : Idx} {k : ℕ} (hi : i ∈ cube k) (hj : j ∈ cube k) :
    j-i ∈ cube (k+k) := by
  simp only [mem_cube,Prod.fst_sub,Prod.snd_sub] at *
  omega

lemma convolution (k : ℕ) (f : Idx → ℝ) :
    (∑ i ∈ cube k, ∑ j ∈ cube k, f (j-i)) / (cube k).card =
      ∑' j, weight k j * f j := by
  rw [tsum_eq_sum (s := cube (k+k)) (by
    intro j hj
    have e : overlap k j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨u,v⟩ := mem_filter.mp hi
      exact hj (by simpa using cube_diff u v)
    simp [weight,e])]
  have aux (i) (hi : i ∈ cube k) :
      (∑ j ∈ cube k, f (j-i)) = ∑ j ∈ cube (k+k), if i+j ∈ cube k then f j else 0 := by
    rw [← sum_filter]
    refine sum_bij' (fun j _ => j-i) (fun j _ => i+j) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨cube_diff hi hj,by simpa⟩
    · intro j hj; exact (mem_filter.mp hj).2
    · intro j _; simp
    · intro j _; simp
    · intro j _; rfl
  rw [sum_congr rfl aux,sum_comm,sum_div]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter,sum_const,nsmul_eq_mul,weight,overlap]
  ring

lemma cube_average {f : Idx → ℝ} (hf : Summable f) :
    Tendsto (fun k => (∑ i ∈ cube k, ∑ j ∈ cube k, f (j-i)) / (cube k).card)
      atTop (𝓝 (∑' j, f j)) := by
  simp_rw [convolution]
  refine tendsto_tsum_of_dominated_convergence (f := fun k j => weight k j * f j)
    hf.norm (fun j => ?_) (Eventually.of_forall (fun k j => ?_))
  · simpa using (weight_tends j).mul_const (f j)
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (weight_bounds k j).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_bounds k j).2
end Mie
