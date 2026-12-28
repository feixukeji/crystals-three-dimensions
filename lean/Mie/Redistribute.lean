import Mie.Second

/-! Transfer the second shell to the directed first bonds. All missing
incidences are within distance 17 of a bad root, even at a stacking fault. -/
noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
open Hcp
set_option maxHeartbeats 1000000
variable {m n A Q Z : ℝ} {p i k : E} {F : Finset E}

def radialRow (n : ℝ) (F : Finset E) (p : E) (Z : ℝ) :=
  if Good n F p then ∑ k ∈ first F p, deviation Z p k else 0

def received (n : ℝ) (F : Finset E) (i k : E) :=
  ∑ p ∈ commonSites F i k, if Deep n F p 15 then linkWeight F i k p else 0

lemma first_comm (F : Finset E) (f : E → E → ℝ) :
    ∑ p ∈ F, ∑ i ∈ first F p, f p i = ∑ i ∈ F, ∑ p ∈ first F i, f p i := by
  have e (p : E) : first F p = F.filter (Edge p) := by
    ext i
    simp only [mem_filter,first_mem,Edge]
    tauto
  simp only [e,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p _
  rw [show Edge p i ↔ Edge i p from ⟨Edge.symm,Edge.symm⟩]

lemma common_sum (F : Finset E) (i k : E) (f : E → ℝ) :
    ∑ p ∈ commonSites F i k, f p =
      ∑ p ∈ first F i, if Edge k p then f p else 0 := by
  rw [← sum_filter]
  have e : commonSites F i k = (first F i).filter (Edge k) := by
    ext p
    rw [mem_filter,commonSites,mem_inter]
    exact and_congr_right fun h => edge_first (first_mem.mp h).1.2
  rw [e]

theorem equator_total (F : Finset E) (n Z : ℝ) :
    (∑ p ∈ F, if Deep n F p 15 then equator F p Z else 0) =
    ∑ i ∈ F, ∑ k ∈ first F i, received n F i k * deviation Z i k := by
  simp only [equator,ite_sum_zero]
  rw [first_comm]
  apply sum_congr rfl
  intro i _
  have e (p : E) :
      (∑ k ∈ first F p, if Deep n F p 15 then
        (if Edge i k then linkWeight F p i k * deviation Z i k else 0) else 0) =
      ∑ k ∈ first F i, if Edge p k then
        (if Deep n F p 15 then linkWeight F i k p else 0)*deviation Z i k else 0 := by
    have w (k) : linkWeight F p i k = linkWeight F i k p := by
      rw [linkWeight,linkWeight,degreeOn.rotate]
    by_cases hd : Deep n F p 15
    · simp only [hd,ite_true,w,← common_sum,commonSites,inter_comm (first F p)]
    · simp [hd]
  rw [sum_congr rfl (fun p _ => e p),sum_comm]
  apply sum_congr rfl
  intro k _
  rw [received,common_sum,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [show Edge p k ↔ Edge k p from ⟨Edge.symm,Edge.symm⟩]
  split <;> simp

namespace Star.Fan
variable (f : Fan F i)
include f

lemma full_link (hk : k ∈ first F i) :
    (∀ p ∈ commonSites F i k, 0 ≤ linkWeight F i k p) ∧
    ∑ p ∈ commonSites F i k, linkWeight F i k p = 4 := by
  obtain ⟨a,rfl⟩ := f.get hk
  constructor
  · intro p hp
    obtain ⟨b,rfl⟩ := f.get (mem_inter.mp hp).1
    have he := f.bond.mp (in_common.mp hp).2.2
    have u := corner_count _ _ _ he
    rw [linkWeight,f.triangle_size,sub_nonneg]
    exact_mod_cast (show linkSize f.h a b ≤ 2 by omega)
  rw [common_sum,f.sum_radial]
  simp only [linkWeight,f.triangle_size,f.bond,← sum_filter,sum_sub_distrib,sum_const,
    nsmul_eq_mul,← Nat.cast_sum,(link_count f.h a).1,(link_count f.h a).2]
  norm_num

lemma receive_range (hk : k ∈ first F i) (n : ℝ) :
    0 ≤ received n F i k ∧ received n F i k ≤ 4 := by
  obtain ⟨l,r⟩ := f.full_link hk
  constructor
  · apply sum_nonneg
    intro p hp
    split
    · exact l _ hp
    · exact le_rfl
  · rw [← r]
    apply sum_le_sum
    intro p hp
    split
    · exact le_rfl
    · exact l _ hp
end Star.Fan

lemma receive_bound (s : Steep m n) (h : nearBox A Q) (hi : i ∈ F) :
    4*radialRow n F i (A+Q) - 48*nearbyBad n F i 17 ≤
    ∑ k ∈ first F i, received n F i k * deviation (A+Q) i k := by
  have u (k) (hk : k ∈ first F i) : deviation (A+Q) i k ≤ 1 := by
    unfold deviation
    nlinarith only [h.1,h.2.2.1,pow_le_pow_left₀ dist_nonneg (first_mem.mp hk).2 2]
  by_cases hd : Deep n F i 17
  · obtain ⟨f⟩ := (hd.restrict i (r := 3) (by norm_num)).fan Ground.l12 s hi
    have g := hd.self hi (by norm_num)
    rw [radialRow,ite_eq_left g,mul_sum]
    apply (sub_le_self _ (mul_nonneg (by norm_num) (nearby_nn _ _ _ _))).trans
    apply sum_le_sum
    intro k hk
    have e : received n F i k = 4 := by
      rw [← (f.full_link hk).2]
      exact sum_congr rfl fun p hp => ite_eq_left
        (hd.restrict p (by linarith [(in_common.mp hp).2.1.2]))
    rw [e]
  have b := shallow hd
  by_cases g : Good n F i
  · rw [radialRow,ite_eq_left g]
    have l : ∑ k ∈ first F i, (4*deviation (A+Q) i k-4) ≤
        ∑ k ∈ first F i, received n F i k * deviation (A+Q) i k := by
      apply sum_le_sum
      intro k hk
      have t : 0 ≤ received n F i k ∧ received n F i k ≤ 4 := by
        by_cases e : Deep n F i 3
        · obtain ⟨f⟩ := e.fan Ground.l12 s hi
          exact f.receive_range hk n
        have r : received n F i k = 0 := by
          apply sum_eq_zero
          intro p hp
          exact ite_eq_right (fun he => e (he.restrict i (by
            rw [dist_comm]; linarith [(in_common.mp hp).2.1.2])))
        rw [r]; norm_num
      linarith only [mul_le_mul_of_nonneg_left (u k hk) (sub_nonneg.mpr t.2),t.1]
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,g.1] at l
    push_cast at l
    linarith only [l,b]
  rw [radialRow,ite_eq_right g]
  have z (k : E) : received n F i k = 0 := by
    apply sum_eq_zero
    intro p hp
    exact ite_eq_right fun he => g (he i (mem_filter.mpr ⟨hi,by
      rw [dist_comm]; linarith [(in_common.mp hp).2.1.2]⟩))
  simp only [z,zero_mul,sum_const_zero]
  linarith only [b]

theorem second_global (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) :
    6*W m n (A+Q)*F.card + slopeV m n (A+Q) * (∑ p ∈ F, radialRow n F p (A+Q)) -
      1e-18*(∑ p ∈ F, costBall n A Q F p) - 1e-18*(∑ p ∈ F, bad n F p) ≤
    ∑ p ∈ F, secondRow m n F p := by
  have t (p) (hp : p ∈ F) :
      6*W m n (A+Q) + slopeV m n (A+Q)/4 *
      (if Deep n F p 15 then equator F p (A+Q) else 0) -
        1e-18*costBall n A Q F p ≤ secondRow m n F p := by
    split
    · next hd =>
      obtain ⟨f⟩ := (hd.restrict p (r := 3) (by norm_num)).fan Ground.l12 s hp
      exact f.second_lower s h hp hd
    · next hn =>
      have z : 1 ≤ A+Q := by linarith [h.1.1,h.1.2.2.1]
      have hz : 1 ≤ Real.sqrt (A+Q) := by
        nlinarith [Real.sq_sqrt (zero_le_one.trans z),Real.sqrt_nonneg (A+Q)]
      rw [W_eq m n (zero_le_one.trans z),secondRow,ite_eq_right hn]
      linarith only [ball_nn n A Q F p,attraction s hz,Real.rpow_nonneg (Real.sqrt_nonneg (A+Q)) (-n)]
  have r := sum_le_sum t
  have b := sum_le_sum (fun _ hi => receive_bound s h.1 hi (F := F))
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,equator_total] at r b
  have l : ∑ p ∈ F, nearbyBad n F p 17 ≤ 50000*∑ p ∈ F, bad n F p :=
    reorder (bad_nn _ _) (fun q => by linarith only [around_bound ha q (by norm_num : (0:ℝ)≤17)])
  have g := second_slope s h.1
  have hb := sum_nonneg (s := F) (fun p _ => bad_nn n F p)
  linarith only [r,mul_le_mul_of_nonneg_left b g.1,mul_le_mul_of_nonneg_left l g.1,
    mul_le_mul_of_nonneg_right (g.2.trans (lip_small s)) hb,hb]
end Mie
