import Mie.Rates
import Mie.Counting

noncomputable section
open scoped Classical
open Ground (E)
open Real Finset
namespace Mie
variable {F : Finset E} {m n r : ℝ}

private lemma power_scale (s : Steep m n) :
    n*(1.90:ℝ)^(101-n) ≤ (2e-11*1.90^101)*gain n := by
  have h := scale_comparison s (r := 1.90^2) (c := 2e-11)
    (by norm_num) (by norm_num) (by norm_num)
  have e : ((1.90:ℝ)^2)^(-(n/2)) = 1.90^(-n) := by
    rw [← rpow_two,← rpow_mul (by norm_num : (0:ℝ) ≤ 1.90)]; ring_nf
  rw [e] at h
  rw [sub_eq_add_neg,rpow_add (by norm_num : (0:ℝ)<1.90),
    show (1.90:ℝ)^(101:ℝ) = (1.90:ℝ)^101 by norm_num]
  linarith only [h]

private lemma attraction_scaled (s : Steep m n) (hr : 1.90 ≤ r) :
    -((2e-11*1.90^101)*gain n) * (2/r^100) ≤ V m n r := by
  have h : 0 < r := by linarith
  have hb := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (by norm_num) hr (by linarith [s.2.1] : 101-n ≤ 0)) s.npos.le
  have he : n*r*r^(-n) = n*r^(101-n)*(1/r^100) := by
    rw [← rpow_natCast r 100,one_div, mul_assoc n (r^(101-n)),← div_eq_mul_inv,← rpow_sub h]
    push_cast
    rw [show 101-n-100 = 1+ -n by ring,rpow_add h,rpow_one]; ring
  apply le_trans _ (attractive_lower s (by linarith))
  rw [neg_mul,neg_mul,neg_mul,neg_le_neg_iff,he]
  apply mul_le_mul (hb.trans (power_scale s)) (by gcongr; norm_num)
  · positivity
  · exact mul_nonneg (by positivity) (gain_pos _).le

theorem remote_floor (s : Steep m n) (ha : Apart 0.99 F) (p : E) :
    -1e-6*gain n ≤ remote m n F p := by
  rw [remote]
  split
  · rw [← sum_filter]
    let S := F.filter fun y => 1.90 < dist p y
    have d (q) (hq : q ∈ S) : 1.90 ≤ dist p q := (mem_filter.mp hq).2.le
    have hs : Apart 0.99 S := ha.mono (filter_subset _ _)
    have hu := dyadic le_rfl (by norm_num) (by norm_num) hs d
    have hv := sum_le_sum (s := S) fun q hq => attraction_scaled s (d q hq)
    rw [← mul_sum] at hv
    apply le_trans _ hv
    have hc : (2e-11*1.90^101) * (∑ q ∈ S, 2/dist p q^100) ≤ 1e-6 := by linarith only [hu]
    linarith only [mul_le_mul_of_nonneg_right hc (gain_pos n).le]
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (gain_pos _).le
end Mie
