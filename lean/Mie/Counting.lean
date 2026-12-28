import Mie.Multiplicity

/-! Redistribute all retained directed interactions of lengths in
(1.2,1.90] among their common neighbours. Contributions at incomplete
boundaries have the sign needed for a lower bound. -/
noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
open Mie.Star
variable {m n : ℝ} {p q y : E} {F : Finset E}
set_option maxHeartbeats 900000

def band (m n : ℝ) (p y : E) :=
  if 1.2 < dist p y ∧ dist p y ≤ 1.90 then V m n (dist p y) else 0

def remote (m n : ℝ) (F : Finset E) (p : E) :=
  if Deep n F p 30 then ∑ y ∈ F, if 1.90 < dist p y then V m n (dist p y) else 0 else 0

def cellTerms (m n : ℝ) (F : Finset E) (q : E) :=
  if Deep n F q 15 then
    ∑ p ∈ first F q, ∑ y ∈ first F q, band m n p y / (commonSites F p y).card
  else 0

private def share (m n : ℝ) (F : Finset E) (q p y : E) :=
  if Deep n F q 15 ∧ q ∈ commonSites F p y then
    band m n p y / (commonSites F p y).card else 0

lemma band_nonpos (s : Steep m n) (p y : E) : band m n p y ≤ 0 := by
  unfold band
  split
  · next h =>
    exact (attraction s (by linarith [h.1] : 1 ≤ dist p y)).trans
      (neg_nonpos.mpr (Real.rpow_nonneg dist_nonneg _))
  · exact le_rfl

private lemma paid (H : Ground.L12) (s : Steep m n) (hp : p ∈ F) (hy : y ∈ F)
    (hd : Deep n F p 30) :
    ∑ q ∈ F, share m n F q p y = band m n p y := by
  by_cases h : 1.2 < dist p y ∧ dist p y ≤ 1.90
  · obtain ⟨q,hq,hqy⟩ := (hd.restrict p (r := 9) (by norm_num)).two_step H s hp hy
      (by linarith [h.1]) h.2
    have ne : (commonSites F p y).Nonempty := by
      have hm := (first_mem.mp hq).1.2
      exact ⟨q,in_common.mpr ⟨hm,(edge_first hm).mp hq,((edge_first hy).mp hqy).symm⟩⟩
    have sub : commonSites F p y ⊆ F := fun _ hq => (in_common.mp hq).1
    rw [← sum_subset sub (by
      intro i _ hi
      simp [share,hi])]
    have e (z) (hz : z ∈ commonSites F p y) :
        share m n F z p y = band m n p y / (commonSites F p y).card :=
      ite_eq_left (And.intro (hd.restrict z (by linarith [(in_common.mp hz).2.1.2])) hz)
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_div_cancel₀]
    exact_mod_cast (card_pos.mpr ne).ne'
  · simp [share,band,h]

private lemma edge_sym (hp : p ∈ F) (hq : q ∈ F) : p ∈ first F q ↔ q ∈ first F p :=
  (edge_first hp).trans ((show Edge q p ↔ Edge p q from ⟨Edge.symm,Edge.symm⟩).trans
    (edge_first hq).symm)

private lemma distribute (hq : q ∈ F) :
    cellTerms m n F q = ∑ p ∈ F, ∑ y ∈ F, share m n F q p y := by
  rw [cellTerms]
  split
  · next h =>
    have sub : first F q ⊆ F := fun _ hu => (first_mem.mp hu).1.2
    rw [← sum_subset sub (f := fun p => ∑ y ∈ F, share m n F q p y) (by
      intro p hp hn
      simp only [share,commonSites,mem_inter,← edge_sym hp hq,hn,false_and,and_false,ite_false,
        sum_const_zero])]
    apply sum_congr rfl
    intro p hp
    have u := (edge_sym (sub hp) hq).mp hp
    rw [← sum_subset sub (f := fun y => share m n F q p y) (by
      intro y hy hn
      simp [share,commonSites,← edge_sym hy hq,hn])]
    apply sum_congr rfl
    intro y hy
    exact (ite_eq_left (And.intro h (mem_inter.mpr ⟨u,(edge_sym (sub hy) hq).mp hy⟩))).symm
  · next h => simp [share,h]

private lemma share_total (m n : ℝ) (F : Finset E) :
    ∑ q ∈ F, cellTerms m n F q = ∑ p ∈ F, ∑ y ∈ F, ∑ q ∈ F, share m n F q p y := by
  rw [sum_congr rfl (fun q hq => distribute (m := m) (n := n) hq),sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

lemma tail_split (m n : ℝ) (F : Finset E) (p : E) :
    tail m n F p = (∑ y ∈ F, band m n p y) +
      ∑ y ∈ F, if 1.90 < dist p y then V m n (dist p y) else 0 := by
  have e : outer F p = F.filter fun y => 1.2 < dist p y := by
    ext y; rw [outer_mem,mem_filter]
  rw [tail,e,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  unfold band
  rcases lt_or_ge 1.90 (dist p y) with h|h
  · simp [h,not_le.mpr h,show 1.2 < dist p y by linarith]
  · simp [h,not_lt.mpr h]

private lemma charge (H : Ground.L12) (s : Steep m n) (hp : p ∈ F) :
    (∑ y ∈ F, ∑ q ∈ F, share m n F q p y) + remote m n F p ≤ retained m n F p := by
  by_cases h : Deep n F p 30
  · rw [remote,retained,ite_eq_left h,ite_eq_left h,tail_split]
    exact le_of_eq (congrArg (· + _) (sum_congr rfl (fun _ hy => paid H s hp hy h)))
  · rw [remote,retained,ite_eq_right h,ite_eq_right h,add_zero]
    apply sum_nonpos
    intro y _
    apply sum_nonpos
    intro q _
    rw [share]; split
    · exact div_nonpos_of_nonpos_of_nonneg (band_nonpos s _ _) (by positivity)
    · exact le_rfl

theorem distribute_tail (H : Ground.L12) (s : Steep m n) (F : Finset E) :
    (∑ q ∈ F, cellTerms m n F q) + (∑ p ∈ F, remote m n F p) ≤
      ∑ p ∈ F, retained m n F p := by
  rw [share_total,← sum_add_distrib]
  exact sum_le_sum fun _ hp => charge H s hp
end Mie
