import Mie.First

/-! Loss through radius 1.2. Extra interactions at good roots are charged
to compressed bonds in the same ball. -/
noncomputable section
open scoped Classical
open Ground Finset
namespace Mie
variable {m n R : ℝ} {p q : E} {F : Finset E}

def costExtra (m n : ℝ) (F : Finset E) (p : E) := ∑ q ∈ extra F p, V m n (dist p q)
def bad (n : ℝ) (F : Finset E) (p : E) : ℝ := if Good n F p then 0 else 1
def badLoss (m n : ℝ) (F : Finset E) (p : E) := bad n F p * loss m n F p
def localLoss (m n : ℝ) (F : Finset E) (p : E) :=
  ∑ q ∈ around F p 1.2, badLoss m n F q

lemma bad_nn (n : ℝ) (F : Finset E) (p : E) : 0 ≤ bad n F p := by
  unfold bad; split <;> norm_num
lemma badLoss_nn (s : Steep m n) (F : Finset E) (p : E) : 0 ≤ badLoss m n F p :=
  mul_nonneg (bad_nn _ _ _) (loss_nn s _ _)

lemma around_bound (ha : Apart 0.99 F) (p : E) (hR : 0 ≤ R) :
    ((around F p R).card:ℝ)*0.99^3 ≤ (0.99+2*R)^3 := count_near (by norm_num) p ha hR

lemma around_count (ha : Apart 0.99 F) (p : E) : ((around F p 1.2).card:ℝ) ≤ 42 := by
  linarith only [around_bound ha p (by norm_num : (0:ℝ) ≤ 1.2)]

set_option maxRecDepth 4096 in
lemma extra_bound (s : Steep m n) (ha : Apart 0.99 F) (hr : 1 ≤ R)
    (hl : ∀ q ∈ extra F p, R ≤ dist p q) {c : ℝ} (hc : 84 ≤ c*R^200) :
    -c ≤ costExtra m n F p := by
  have hs : extra F p ⊆ around F p 1.2 := by
    intro q hq
    obtain ⟨⟨⟨_,hm⟩,_⟩,hu⟩ := extra_mem.mp hq
    exact mem_filter.mpr ⟨hm,hu⟩
  have hk : ((extra F p).card:ℝ) ≤ 42 :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (around_count ha p)
  have h : ∑ _q ∈ extra F p, -(2 / R^200) ≤ costExtra m n F p := by
    apply sum_le_sum
    intro q hq
    have u := hl q hq
    apply le_trans _ (far200 s (hr.trans u))
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (by norm_num)
      (pow_pos (zero_lt_one.trans_le hr) 200) (pow_le_pow_left₀ (zero_le_one.trans hr) u 200))
  rw [sum_const,nsmul_eq_mul,mul_neg,← mul_div_assoc] at h
  apply le_trans _ h
  rw [neg_le_neg_iff,div_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _)]
  linarith

lemma near_radius (H : L12) (ha : Apart 0.99 F) (hp : p ∈ F)
    (hk : (first F p).card = 12) (q) (hq : q ∈ extra F p) :
    1.1274 - stretch F p ≤ dist p q := by
  have h := extra_radius H hp hk le_rfl (ha.mono (filter_subset _ _)) hq
  linarith

lemma extra_coarse (s : Steep m n) (ha : Apart 0.99 F) (p : E) :
    -0.23 ≤ costExtra m n F p :=
  extra_bound s ha (R := 1.03) (by norm_num) (fun _ h => (extra_mem.mp h).1.2.le)
    (by norm_num)

lemma small_stretch (H : L12) (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F)
    (hk : (first F p).card = 12) (ht : stretch F p ≤ 0.001) :
    -4e-9 ≤ costExtra m n F p :=
  extra_bound s ha (R := 1.1264) (by norm_num)
    (fun q hq => by linarith only [ht,near_radius H ha hp hk q hq]) (by norm_num)

lemma full_bad (H : L12) (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F)
    (hk : (first F p).card = 12) (hg : ¬ Good n F p) :
    0.1 * loss m n F p + 3e-9 ≤ loss m n F p + costExtra m n F p := by
  by_cases ht : stretch F p ≤ 0.001
  · obtain ⟨q,hq,hd⟩ := not_forall.mp (fun h => hg ⟨hk,h⟩) |>.imp fun _ => not_imp.mp
    have h := (bond_bad s (dist_pos.mpr (first_mem.mp hq).1.1.symm)
      (first_mem.mp hq).2 (le_of_not_ge hd)).trans (loss_edge s hq)
    linarith only [h,small_stretch H s ha hp hk ht]
  by_cases h₁ : stretch F p ≤ 0.015
  · have u := extra_bound s ha (p := p) (R := 1.1124) (by norm_num)
      (fun q hq => by linarith only [h₁,near_radius H ha hp hk q hq])
      (c := 5e-8) (by norm_num)
    linarith only [u,loss_large s ha hp hk (t := 0.00008) (by norm_num) (by linarith)]
  by_cases h₂ : stretch F p ≤ 0.05
  · have u := extra_bound s ha (p := p) (R := 1.0774) (by norm_num)
      (fun q hq => by linarith only [h₂,near_radius H ha hp hk q hq])
      (c := 0.00003) (by norm_num)
    linarith only [u,loss_large s ha hp hk (t := 0.001) (by norm_num) (by linarith)]
  have u := loss_linear s ha hp
  rw [hk] at u
  push_cast at u
  linarith only [u,h₂,extra_coarse s ha p]

lemma Good.small (hg : Good n F p) :
    stretch F p ≤ 12 * δ n := by
  have h := sum_le_sum (s := first F p) (fun q hq => (le_abs_self _).trans (hg.2 q hq))
  rw [sum_const,nsmul_eq_mul,hg.1] at h
  push_cast at h
  exact h

lemma charge_extra (H : L12) (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F)
    (hg : Good n F p) : 0 ≤ costExtra m n F p + 1e-6 * localLoss m n F p := by
  have hn : 0 ≤ localLoss m n F p := sum_nonneg fun _ _ => badLoss_nn s _ _
  by_cases he : (extra F p).Nonempty
  · obtain ⟨q,hq⟩ := he
    have ht : stretch F p ≤ 0.001 := by linarith [hg.small,(delta_bounds s).2]
    have hc : ∃ a ∈ around F p 1.2, ∃ b ∈ around F p 1.2, a ≠ b ∧ dist a b < 0.996 := by
      by_contra! h
      have u := extra_radius H hp hg.1 (by norm_num : (0.99:ℝ) ≤ 0.996)
        (fun _ h₁ _ h₂ ne => h _ h₁ _ h₂ ne) hq
      linarith [hg.small,(delta_bounds s).2,(extra_mem.mp hq).2]
    obtain ⟨a,ha',b,hb,ne,hd⟩ := hc
    have hm : b ∈ first F a := first_mem.mpr ⟨⟨ne.symm,(mem_filter.mp hb).1⟩,by linarith⟩
    have h := (bond_loss s (first_dist ha (mem_filter.mp ha').1 hm) (first_mem.mp hm).2).1
    have hn' : ¬Good n F a := fun u => by
      have hd' := (abs_le.mp (u.2 b hm)).1
      linarith [(delta_bounds s).2]
    have hi : badLoss m n F a ≤ localLoss m n F p :=
      single_le_sum (fun y _ => badLoss_nn s F y) ha'
    rw [badLoss,bad,ite_eq_right hn',one_mul] at hi
    have hw : (0.004:ℝ)^2 ≤ (dist a b-1)^2 := by nlinarith
    linarith only [hw,hi,h,loss_edge s hm,small_stretch H s ha hp hg.1 ht]
  · rw [costExtra,not_nonempty_iff_eq_empty.mp he,sum_empty]
    linarith

theorem near_loss (H : L12) (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F) :
    loss m n F p - 0.9 * badLoss m n F p + 3e-9 * bad n F p ≤
      12 - (first F p).card + loss m n F p + costExtra m n F p + 1e-6 * localLoss m n F p := by
  have hn : 0 ≤ localLoss m n F p := sum_nonneg fun _ _ => badLoss_nn s _ _
  by_cases hg : Good n F p
  · rw [badLoss,bad,ite_eq_left hg,hg.1]
    push_cast
    linarith only [loss_nn s F p,charge_extra H s ha hp hg]
  rw [badLoss,bad,ite_eq_right hg]
  rcases lt_trichotomy (first F p).card 12 with hk|hk|hk
  · have hl : ((first F p).card:ℝ) ≤ 11 := by
      exact_mod_cast (show (first F p).card ≤ 11 by omega)
    linarith only [hl,hn,extra_coarse s ha p,loss_nn s F p]
  · rw [hk]; push_cast; linarith only [hn,full_bad H s ha hp hk hg]
  · linarith only [hn,crowded H s ha hp hk,extra_coarse s ha p]
end Mie
