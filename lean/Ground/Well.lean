import Ground.Statement
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

variable {a : Params} {r : ℝ}

def σ (a : Params) := a.s * (0.26*(1-a.d) - 13*a.d*(1+1/a.p)) - 1
def rad (a : Params) := 1+1/a.s

lemma Slack.d (h : Slack a) : 0 < a.d := h.2.1
lemma Slack.p (h : Slack a) : 0 < a.p := lt_of_lt_of_le zero_lt_one h.1
lemma Slack.s (h : Slack a) : 0 < a.s := h.2.2.1
lemma Slack.sig (h : Slack a) : 0 < σ a := h.2.2.2
lemma Slack.small (h : Slack a) : a.d < 0.02 ∧ rad a < 1.26*(1-a.d) := by
  have h₁ := (div_lt_iff₀' h.s).mpr (show 1 < a.s *
    (0.26*(1-a.d)-13*a.d*(1+1/a.p)) by linarith [h.2.2.2])
  have hd := mul_pos h.d (one_div_pos.mpr h.p)
  unfold rad
  constructor <;> linarith [one_div_pos.mpr h.s,h.d]
lemma Slack.hr (h : Slack a) : 1 < rad a ∧ rad a < 1.26 := by
  exact ⟨lt_add_of_pos_right _ (one_div_pos.mpr h.s),by linarith [h.small.2,h.d]⟩
lemma Slack.core (h : Slack a) : 0.98 < 1-a.d := by linarith [h.small.1]

lemma L_nn (t : ℝ) : 0 ≤ L t := by unfold L; split <;> positivity
lemma S_bounds (t : ℝ) : 0 ≤ S t ∧ S t ≤ 1 := by
  have ht := L_nn t
  have ht' := L_nn (1-t)
  have hp : 0 < L t + L (1-t) := by
    rcases lt_or_ge 0 t with h|h
    · exact add_pos_of_pos_of_nonneg (by rw [L,if_pos h]; positivity) ht'
    · exact add_pos_of_nonneg_of_pos ht (by rw [L,if_pos (by linarith)]; positivity)
  exact ⟨div_nonneg ht hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩

lemma S_zero (h : r ≤ 0) : S r = 0 := by simp [S, L, not_lt.mpr h]
lemma S_one (h : 1 ≤ r) : S r = 1 := by
  simp [S, L, show 0 < r by linarith, show ¬0 < 1-r by linarith, Real.exp_ne_zero]

lemma P_one (h : r ≤ 1.77) : P r = 1 := by rw [P,S_zero (by norm_num at *; linarith)]; ring
lemma P_zero (h : 1.86 ≤ r) : P r = 0 := by rw [P,S_one (by norm_num at *; linarith)]; ring
lemma P_bounds (t : ℝ) : 0 ≤ P t ∧ P t ≤ 1 := by
  unfold P
  constructor <;> linarith [(S_bounds ((t-1.77)/0.09)).1,(S_bounds ((t-1.77)/0.09)).2]

lemma bump_nn (r : ℝ) : 0 ≤ H₀ ((r-1.60)/0.12) := by unfold H₀; split <;> positivity
lemma bump_pos (h : r^2 = 8/3) (hr : 0 ≤ r) : 0 < H₀ ((r-1.60)/0.12) := by
  rw [H₀, if_pos (abs_lt.mpr (by norm_num at *; constructor <;> nlinarith))]
  positivity
lemma bump_zero (h : r^2 ≤ 2 ∨ 3 ≤ r^2) (hr : 0 ≤ r) : H₀ ((r-1.60)/0.12) = 0 := by
  rw [H₀, if_neg]
  intro h'
  obtain ⟨l,u⟩ := abs_lt.mp h'
  norm_num at *
  rcases h with h|h <;> nlinarith

lemma U_unit (h : Slack a) : U a 1 = -1 := by
  have hd := h.d
  have hp := h.p
  simp only [U,sub_self,mul_zero,zero_add,C,S_zero (by norm_num : ((0:ℝ)-0.6)/0.4 ≤ 0),
    Real.rpow_add_one hd.ne' a.p]
  have : 0 < a.d ^ a.p := by positivity
  field_simp
  <;> ring

lemma U_far (h : Slack a) (hr : rad a ≤ r) : U a r = 0 := by
  have hs := (div_le_iff₀' h.s).mp (show 1/a.s ≤ r-1 by unfold rad at hr; linarith)
  simp only [U,C]
  rw [S_one (by norm_num at *; linarith)]
  simp

private lemma bracket (h : Slack a) {t : ℝ} (ht : 0 < t+a.d) :
    t^2/(t+a.d) ≤ t-a.d/a.p + a.d^(a.p+1)/(a.p*(t+a.d)^a.p) := by
  have hd := h.d
  have hp := h.p
  have b := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ a.d/(t+a.d)-1 by linarith [div_pos hd ht]) h.1
  rw [add_sub_cancel, Real.div_rpow hd.le ht.le] at b
  rw [Real.rpow_add_one hd.ne']
  calc
    _ = t-a.d/a.p + a.d/a.p*(1+a.p*(a.d/(t+a.d)-1)) := by field_simp; ring
    _ ≤ t-a.d/a.p + a.d/a.p*(a.d^a.p/(t+a.d)^a.p) := by gcongr
    _ = _ := by ring

lemma le_cut (v z : ℝ) : min z 0 ≤ C v * z := by
  have ⟨l,u⟩ := S_bounds ((v-0.6)/0.4)
  unfold C
  rcases le_total z 0 with hz|hz
  · rw [min_eq_left hz]; nlinarith
  · rw [min_eq_right hz]; nlinarith

lemma U_linear (h : Slack a) (hr : 1-a.d < r) (hu : r < rad a) :
    -1 + a.s*(r-1-a.d/a.p) ≤ U a r := by
  have hd := h.d
  have hp := h.p
  have hs := h.s
  have hx : 0 < r-1+a.d := by linarith
  have ub := (lt_div_iff₀' hs).mp (show r-1 < 1/a.s by unfold rad at hu; linarith)
  apply le_trans _ (le_cut _ _)
  apply le_min
  · gcongr; exact le_add_of_nonneg_right (by positivity)
  · nlinarith [mul_pos hs (div_pos hd hp)]

def coeff (a : Params) := min 1 (a.s/2)
lemma Slack.co (h : Slack a) : 0 < coeff a := lt_min zero_lt_one (half_pos h.s)

lemma U_quad (h : Slack a) (hr : 1-a.d < r) (hu : r ≤ 2) :
    coeff a * (r-1)^2 ≤ U a r + 1 := by
  have hx : 0 < r-1+a.d := by linarith
  have hs := h.s
  rw [← sub_le_iff_le_add]
  apply le_trans _ (le_cut _ _)
  apply le_min
  · have b := mul_le_mul_of_nonneg_left (bracket h hx) hs.le
    have c := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (a.s/2)) (sq_nonneg (r-1))
    have q : (r-1)^2/2 ≤ (r-1)^2/(r-1+a.d) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hx (by linarith [h.small.1])
    unfold coeff
    linarith [mul_le_mul_of_nonneg_left q hs.le]
  · have c := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (a.s/2)) (sq_nonneg (r-1))
    unfold coeff
    nlinarith [h.core]
lemma U_ge (h : Slack a) (hr : 1-a.d < r) (hu : r ≤ 2) : -1 ≤ U a r := by
  linarith [U_quad h hr hu,mul_nonneg h.co.le (sq_nonneg (r-1))]

end Ground
