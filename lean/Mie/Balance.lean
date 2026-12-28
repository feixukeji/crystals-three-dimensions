import Mie.Far
noncomputable section
open scoped Classical
open Ground Finset
namespace Mie
variable {m n R : ℝ} {p : E} {F : Finset E}

/-- Full first-bond energy at good sites, a positive remainder at bad sites,
and the unmodified tail at distance greater than 30 from all bad sites. -/
def siteBudget (m n : ℝ) (F : Finset E) (p : E) :=
  -12 + loss m n F p - 0.901 * badLoss m n F p + 2.9e-9 * bad n F p + retained m n F p

lemma reorder {f : E → ℝ} (hn : ∀ p, 0 ≤ f p) {c : ℝ}
    (hc : ∀ p, ((around F p R).card : ℝ) ≤ c) :
    (∑ p ∈ F, ∑ q ∈ around F p R, f q) ≤ c * ∑ q ∈ F, f q := by
  simp only [around,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro q _
  simp_rw [dist_comm _ q]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc q) (hn q)

lemma row_split (s : Steep m n) (hp : p ∈ F) :
    (∑ q ∈ F, pair m n p q) =
      loss m n F p - (first F p).card + costExtra m n F p + tail m n F p := by
  rw [← sum_erase_add _ _ hp,show pair m n p p = 0 by simp [pair],add_zero]
  simp_rw [pair_eq s]
  rw [← sum_filter_add_sum_filter_not (F.erase p) (fun q => dist p q ≤ 1.03),
    ← sum_filter_add_sum_filter_not ((F.erase p).filter fun q => ¬dist p q ≤ 1.03)
      (fun q => dist p q ≤ 1.2)]
  simp only [loss,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,first,costExtra,extra,tail,outer]
  ring

private lemma directed (H : L12) (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F) :
    siteBudget m n F p + 0.001 * badLoss m n F p + 1e-10 * bad n F p -
      1e-6 * localLoss m n F p - 7e-14 * nearbyBad n F p 1.26 - 6e-18 * nearbyBad n F p 30 ≤
        ∑ q ∈ F, pair m n p q := by
  rw [row_split s hp,siteBudget]
  linarith only [near_loss H s ha hp,drop_tail H s ha hp]

theorem balance (H : L12) (s : Steep m n) (ha : Apart 0.99 F) :
    (∑ p ∈ F, siteBudget m n F p) ≤ 2 * energy m n F := by
  have t := sum_le_sum (s := F) (fun _ h => directed H s ha h)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at t
  have h₁ : ∀ p, ((around F p 1.26).card:ℝ) ≤ 46 := fun p => by
    linarith only [around_bound ha p (by norm_num : (0:ℝ) ≤ 1.26)]
  have h₂ : ∀ p, ((around F p 30).card:ℝ) ≤ 240000 := fun p => by
    linarith only [around_bound ha p (by norm_num : (0:ℝ) ≤ 30)]
  have b := reorder (badLoss_nn s F) (around_count ha)
  have b₁ := reorder (bad_nn n F) h₁
  have b₂ := reorder (bad_nn n F) h₂
  have u := sum_nonneg (s := F) (fun p _ => bad_nn n F p)
  have v := sum_nonneg (s := F) (fun p _ => badLoss_nn s F p)
  unfold localLoss nearbyBad at t
  rw [energy]
  linarith only [t,b,b₁,b₂,u,v]

lemma siteBudget_floor (H : L12) (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F) :
    -12-6e-18 + 0.099 * loss m n F p + 2.9e-9 * bad n F p ≤ siteBudget m n F p := by
  unfold siteBudget badLoss bad
  split <;> linarith only [retained_floor H s ha hp,loss_nn s F p]

theorem close_bound (H : L12) (s : Steep m n) : FiniteBound m n (-6-3e-18) := by
  apply SeparatedBound.finite _ s
  intro F _ ha
  have u : (∑ _p ∈ F, (-12-6e-18:ℝ)) ≤ ∑ p ∈ F, siteBudget m n F p := by
    apply sum_le_sum
    intro p hp
    linarith only [siteBudget_floor H s ha hp,loss_nn s F p,bad_nn n F p]
  rw [sum_const,nsmul_eq_mul] at u
  linarith only [balance H s ha,u]
end Mie
