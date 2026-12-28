import Mie.MixedExtension

/-! Switching between the symmetric window and the active-label
cutoff costs only the weighted work and the exception counts. -/
noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset Real
namespace Mie
open Hcp
set_option maxHeartbeats 1350000
variable {m n A Q t : ℝ} {F : Finset E} {p : E}

def switching (n A Q : ℝ) (F : Finset E) (p : E) :=
  1e40*weightedWork n A Q F p + 1e-4*radiusCost n A Q F p

lemma switching_nn (n A Q : ℝ) (F : Finset E) (p : E) : 0 ≤ switching n A Q F p :=
  add_nonneg (mul_nonneg (by norm_num) (weighted_nn _ _ _ _ _))
    (mul_nonneg (by norm_num) (radius_nn _ _ _ _ _))

lemma switching_sum (ha : Apart 0.99 F) (n A Q : ℝ) :
    12*∑ p ∈ F, switching n A Q F p ≤ 0.2*reserve n A Q F := by
  simp only [switching,weightedWork,sum_add_distrib,← mul_sum,reserve]
  have w := sum_nonneg (s:=F) fun p _ => work_nn n A Q F p
  have z := add_nonneg (sum_nonneg (s:=F) fun p _ => bad_nn n F p)
    (sum_nonneg (s:=F) fun p _ => cubic_nn n F p)
  linarith only [spread_total ha (work_nn n A Q F),radius_total n A Q ha,w,z]

lemma mass_weight (ht : 1 ≤ t) :
    workMass n A Q F p (120*t) ≤ weightedWork n A Q F p * (3*t)^12 := by
  have h := spread_ball (F:=F) (work_nn n A Q F) (by linarith : 1 ≤ 3*t) p
  rw [show 40*(3*t) = 120*t by ring] at h
  exact h

lemma both_windows (ht : 1 ≤ t) (b : radiusCost n A Q F p*t^18 < 1e-12) :
    Active n A Q F p t ∧ Ready n A Q F p t := by
  have u : Active n A Q F p (3*t) := by
    unfold Active
    rw [mul_pow]
    linarith only [b,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 16 ≤ 18))
      (radius_nn n A Q F p)]
  refine ⟨u.mono (by linarith) (by linarith),?_,?_⟩
  · have e := u.clear (by linarith)
    rwa [show 40*(3*t) = 120*t by ring] at e
  · have e := mul_le_mul_of_nonneg_right (mass_weight (n:=n) (A:=A) (Q:=Q) (F:=F) (p:=p) ht)
      (show 0 ≤ t^6 by positivity)
    rw [mul_pow] at e
    linarith only [e,b,mul_le_mul_of_nonneg_right (weight_control n A Q F p)
      (show 0 ≤ t^18 by positivity)]

lemma switch_cost (ht : 1 ≤ t) (b : 1e-12 ≤ radiusCost n A Q F p*t^18) :
    1e12*t^9*√(weightedWork n A Q F p) ≤ switching n A Q F p*t^18 := by
  have l := sq_sqrt (weighted_nn n A Q F p)
  unfold switching
  linarith only [b,sq_nonneg (1e28*t^9*√(weightedWork n A Q F p)-1),
    congrArg (fun z : ℝ => t^18*z) l,mul_nonneg (weighted_nn n A Q F p)
      (show 0 ≤ t^18 by positivity)]

lemma strain_size (hp : p ∈ F) (hd : Clear n F p 80) (i : Index) :
    |lensq (strainA A F p) (strainQ Q F p) i| ≤ 24*scale i^2*√(weightedWork n A Q F p) := by
  have g := hd.1.self hp (by norm_num)
  let w := √(weightedWork n A Q F p)
  have hw : 0 ≤ w := sqrt_nonneg _
  have b : work n A Q F p ≤ weightedWork n A Q F p := by
    have v := spread_ball (F:=F) (work_nn n A Q F) (t:=1) le_rfl p
    rw [one_pow,mul_one,mul_one] at v
    exact (single_le_sum (fun q _ => work_nn n A Q F q) (show p ∈ around F p 40 from mem_filter.mpr ⟨hp,by norm_num⟩)).trans v
  have d (q) (hq : q ∈ first F p) : |dist p q^2-targetSq F A Q p q| ≤ w := by
    apply (sq_le_sq₀ (abs_nonneg _) hw).mp
    rw [sq_abs,show w^2 = _ from sq_sqrt (weighted_nn n A Q F p)]
    apply le_trans _ b
    rw [work,ite_eq_left g]
    exact single_le_sum (f:=fun q => (dist p q^2-targetSq F A Q p q)^2) (fun _ _ => sq_nonneg _) hq
  have l (f : E → ℝ) (h : ∀ q ∈ first F p, |f q| ≤ w) :
      |(∑ q ∈ first F p, f q)/6| ≤ 2*w := by
    have u := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
    rw [sum_const,nsmul_eq_mul,g.1] at u
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
    push_cast at u; linarith only [u]
  have a : |strainA A F p| ≤ 2*w := l _ (by
    intro q hq
    by_cases e : Horizontal F p q
    · simpa [targetSq,e] using d q hq
    · simp [e,hw])
  have q : |strainQ Q F p| ≤ 2*w := l _ (by
    intro q hq
    by_cases e : Horizontal F p q
    · simp [e,hw]
    · simpa [targetSq,e] using d q hq)
  have e := rate_bound (strainA A F p) ((3*strainQ Q F p-strainA A F p)/2) i
  have u : |(3*strainQ Q F p-strainA A F p)/2| ≤ 4*w := by
    rw [abs_le]; constructor <;> linarith only [abs_le.mp a,abs_le.mp q]
  apply e.trans
  have t := mul_le_mul (add_le_add a u) (pow_le_pow_left₀ (norm_nonneg _) (scale_upper i) 2)
    (sq_nonneg _) (by positivity)
  unfold w at t
  linarith only [t]

namespace Frames
variable (f : Frames n A Q F)

def windowTerm (l : I) (p : E) (i : Index) :=
  if Ready n A Q F p (scale i) then
    dist p (f.loc l p i)^2-lensq (A+strainA A F p) (Q+strainQ Q F p) i else 0

lemma window_sum (ha : Apart 0.99 F) (i : Index) :
    ∑ l, ∑ p ∈ F, f.windowTerm l p i = f.moment (scale i) i := by
  rw [moment,averaged,origin_rel,flags,sum_product]
  apply sum_congr rfl
  intro l _
  rw [sum_filter]
  exact sum_congr rfl fun p hp => by simp only [windowTerm,place,f.loc_self hp ha]

lemma window_difference (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (hp : p ∈ F) (l : I) (i : Index) :
    f.windowTerm l p i - discrepancy n A Q F p (f.axes l p) i ≤
      switching n A Q F p*scale i^18 := by
  have ht := scale_one i
  have e : lensq (A+strainA A F p) (Q+strainQ Q F p) i =
      lensq A Q i + lensq (strainA A F p) (strainQ Q F p) i := by unfold lensq; ring
  have nn := mul_nonneg (switching_nn n A Q F p) (show 0 ≤ scale i^18 by positivity)
  by_cases d : Ready n A Q F p (scale i)
  · rw [windowTerm,ite_eq_left d,discrepancy,ite_eq_left (d.clear ht),e,shiftSq]
    split
    · unfold loc; linarith only [nn]
    · next hn =>
      apply le_trans _ (switch_cost ht (show 1e-12 ≤ radiusCost n A Q F p * scale i^18 from
        le_of_not_gt fun b => hn (both_windows ht b).1))
      have w := f.actual_sq s h ha ht (a:=(l,p)) (flag_mem.mpr ⟨hp,d⟩)
        (i:=origin) (j:=i) (by rw [point_zero,norm_zero]; linarith)
        (by linarith [scale_upper i]) (by rw [origin_rel]; linarith [scale_upper i])
      simp only [place,f.loc_self hp ha,origin_rel] at w
      have b := sqrt_le_sqrt (mass_weight (n:=n) (A:=A) (Q:=Q) (F:=F) (p:=p) ht)
      rw [sqrt_mul (weighted_nn _ _ _ _ _),show (3*scale i)^12 = ((3*scale i)^6)^2 by ring,
        sqrt_sq (by positivity),mul_pow] at b
      linarith only [abs_le.mp w,mul_le_mul_of_nonneg_left b
        (show 0 ≤ scale i^3 by positivity),mul_nonneg (show 0 ≤ scale i^9 by positivity)
        (sqrt_nonneg (weightedWork n A Q F p))]
  rw [windowTerm,ite_eq_right d,discrepancy]
  split
  · next hd =>
    apply le_trans _ (switch_cost ht (show 1e-12 ≤ radiusCost n A Q F p * scale i^18 from
      le_of_not_gt fun b => d (both_windows ht b).2))
    have b := shift_bound s h ha hp (f.framed l p hp hd) i
    have u := sqrt_nonneg (weightedWork n A Q F p)
    linarith only [abs_le.mp b,abs_le.mp (strain_size (A:=A) (Q:=Q) hp hd i),
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 2 ≤ 9)) u,
      mul_nonneg (show 0 ≤ scale i^9 by positivity) u]
  · simpa using nn

end Frames
end Mie
