import Mie.Distant
import Mie.Annuli

/-! Use the same polynomial weight for every scale. This avoids
counting a missing pair in multiple distance bands. -/
noncomputable section
open scoped Classical
open Ground (E)
open Finset Real
namespace Mie
open Mie.Star Hcp
set_option maxHeartbeats 1100000
variable {m n A Q t : ℝ} {F : Finset E} {p q : E}

def radialWeight (r : ℝ) := 1/(max 1 (r/40))^12
def spread (F : Finset E) (g : E → ℝ) (p : E) := ∑ q ∈ F, radialWeight (dist p q)*g q

lemma weight_nn (r : ℝ) : 0 ≤ radialWeight r := by
  have h := zero_lt_one.trans_le (le_max_left (1:ℝ) (r/40))
  unfold radialWeight; positivity

lemma weight_total (ha : Apart 0.99 F) (p : E) : ∑ q ∈ F, radialWeight (dist p q) ≤ 9e6 := by
  let T := F.filter fun q => ¬dist p q ≤ 40
  have lo (q) (hq : q ∈ T) : 40 ≤ dist p q := (lt_of_not_ge (mem_filter.mp hq).2).le
  have t := dyadic12 le_rfl (by norm_num) (by norm_num) (ha.mono (filter_subset _ _)) lo
  have l (q) (hq : q ∈ T) : radialWeight (dist p q) = 2 / dist p q^12 * (40^12/2) := by
    have e := lo q hq
    rw [radialWeight,max_eq_right (by linarith : 1 ≤ dist p q/40),div_pow]
    field_simp
  have u (q) (hq : q ∈ around F p 40) : radialWeight (dist p q) = 1 := by
    rw [radialWeight,max_eq_left (by linarith [(mem_filter.mp hq).2] : dist p q/40 ≤ 1)]
    norm_num
  unfold around at u
  unfold T at l
  rw [← sum_filter_add_sum_filter_not F (fun q => dist p q ≤ 40),sum_congr rfl l,
    sum_congr rfl u,sum_const,nsmul_eq_mul,← sum_mul]
  have b := around_bound ha p (by norm_num : (0:ℝ)≤40)
  unfold around at b; linarith only [t,b]

lemma spread_nn {g : E → ℝ} (hg : ∀ q, 0 ≤ g q) (p : E) : 0 ≤ spread F g p :=
  sum_nonneg fun _ _ => mul_nonneg (weight_nn _) (hg _)

lemma spread_total (ha : Apart 0.99 F) {g : E → ℝ} (hg : ∀ q, 0 ≤ g q) :
    ∑ p ∈ F, spread F g p ≤ 9e6 * ∑ p ∈ F, g p := by
  unfold spread
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro q _
  simp_rw [dist_comm _ q]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (weight_total ha q) (hg q)

lemma spread_ball {g : E → ℝ} (hg : ∀ q, 0 ≤ g q) (ht : 1 ≤ t) (p : E) :
    ∑ q ∈ around F p (40*t), g q ≤ spread F g p * t^12 := by
  unfold spread
  rw [sum_mul]
  have h := zero_lt_one.trans_le ht
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show around F p (40*t) ⊆ F from filter_subset _ _) (fun q _ _ =>
    mul_nonneg (mul_nonneg (weight_nn _) (hg q)) (by positivity)))
  apply sum_le_sum
  intro q hq
  have u : max 1 (dist p q/40) ≤ t := max_le ht (by linarith [(mem_filter.mp hq).2])
  have a := zero_lt_one.trans_le (le_max_left (1:ℝ) (dist p q/40))
  rw [radialWeight,mul_right_comm]
  apply le_mul_of_one_le_left (hg _)
  rw [one_div,inv_mul_eq_div,one_le_div (by positivity)]
  exact pow_le_pow_left₀ a.le u _

def chargeAt (n A Q : ℝ) (F : Finset E) (q : E) := bad n F q + cubic n F q + 1e22*work n A Q F q
def radiusCost (n A Q : ℝ) (F : Finset E) := spread F (chargeAt n A Q F)
def Active (n A Q : ℝ) (F : Finset E) (p : E) (t : ℝ) :=
  radiusCost n A Q F p * t^16 < 1

lemma chargeAt_nn (n A Q : ℝ) (F : Finset E) (q : E) : 0 ≤ chargeAt n A Q F q :=
  add_nonneg (add_nonneg (bad_nn _ _ _) (cubic_nn _ _ _))
    (mul_nonneg (by norm_num) (work_nn _ _ _ _ _))

lemma radius_nn (n A Q : ℝ) (F : Finset E) (p : E) : 0 ≤ radiusCost n A Q F p :=
  spread_nn (chargeAt_nn _ _ _ _) _

lemma radius_total (n A Q : ℝ) (ha : Apart 0.99 F) :
    ∑ p ∈ F, radiusCost n A Q F p ≤ 9e6 *
    ((∑ q ∈ F, bad n F q)+(∑ q ∈ F, cubic n F q)+1e22*(∑ q ∈ F, work n A Q F q)) := by
  have h := spread_total ha (chargeAt_nn n A Q F)
  simpa only [radiusCost,chargeAt,sum_add_distrib,← mul_sum] using h

lemma Active.mono (h : Active n A Q F p t) {u : ℝ} (hu : 0 ≤ u) (ht : u ≤ t) :
    Active n A Q F p u :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu ht 16) (radius_nn _ _ _ _ _)) h

lemma Active.clear (h : Active n A Q F p t) (ht : 1 ≤ t) : Clear n F p (40*t) := by
  have b : ∑ q ∈ around F p (40*t), chargeAt n A Q F q < 1 :=
    lt_of_le_of_lt ((spread_ball (chargeAt_nn _ _ _ _) ht p).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 12 ≤ 16))
        (radius_nn _ _ _ _ _))) h
  have l (q) (hq : q ∈ around F p (40*t)) : bad n F q + cubic n F q < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 1e22)
      (work_nn n A Q F q))) ((single_le_sum (fun y _ => chargeAt_nn n A Q F y) hq).trans_lt b)
  constructor
  · intro q hq
    by_contra he
    have a := l q hq
    rw [bad,ite_eq_right he] at a
    linarith [cubic_nn n F q]
  · intro q hq
    have a := l q hq
    unfold cubic at a ⊢
    split
    · next he => rw [ite_eq_left he] at a; linarith [bad_nn n F q]
    · rfl

def weightedWork (n A Q : ℝ) (F : Finset E) := spread F (work n A Q F)

lemma weighted_nn (n A Q : ℝ) (F : Finset E) (p : E) : 0 ≤ weightedWork n A Q F p :=
  spread_nn (work_nn _ _ _ _) p

lemma weight_control (n A Q : ℝ) (F : Finset E) (p : E) :
    1e22*weightedWork n A Q F p ≤ radiusCost n A Q F p := by
  unfold weightedWork radiusCost spread
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (add_nonneg (bad_nn _ _ _) (cubic_nn _ _ _))) (weight_nn _)

lemma Active.small (h : Active n A Q F p t) (ht : 1 ≤ t) :
    t^8*√(weightedWork n A Q F p) ≤ 1e-11 := by
  apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow,sq_sqrt (weighted_nn _ _ _ _ _),← pow_mul]
  unfold Active at h
  linarith only [h,mul_le_mul_of_nonneg_right (weight_control n A Q F p) (pow_nonneg (by linarith : 0 ≤ t) 16)]
end Mie
