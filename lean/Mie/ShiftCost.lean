import Mie.FlagShift

noncomputable section
open scoped Classical
open Ground (E Rotation)
open Ground.Star Finset Real
namespace Mie
open Hcp
set_option maxHeartbeats 1200000
variable {m n A Q t : ℝ} {F : Finset E} {p q : E}

def allowanceAt (n A Q : ℝ) (F : Finset E) (t : ℝ) (p : E) :=
  1e31*workMass n A Q F p (130*t) + 1e-13*exceptions n F p (130*t)
def unitError (n A Q : ℝ) (F : Finset E) (t : ℝ) :=
  1e-9*reserve n A Q F*t^12

lemma allowance_nn (n A Q : ℝ) (F : Finset E) (t : ℝ) (p : E) : 0 ≤ allowanceAt n A Q F t p :=
  add_nonneg (mul_nonneg (by norm_num) (mass_nn _ _ _ _ _ _))
    (mul_nonneg (by norm_num) (exception_nn _ _ _ _))

lemma error_nn (n A Q : ℝ) (F : Finset E) (t : ℝ) : 0 ≤ unitError n A Q F t :=
  mul_nonneg (mul_nonneg (by norm_num) (reserve_nn _ _ _ _)) (Even.pow_nonneg (by decide) _)

lemma allowance_sum (ha : Apart 0.99 F) (n A Q : ℝ) (ht : 1 ≤ t) :
    ∑ a ∈ (univ : Finset I) ×ˢ F, allowanceAt n A Q F t a.2*t^6 ≤ unitError n A Q F t := by
  have bound (p) : ((around F p (130*t)).card:ℝ) ≤ 2e7*t^3 := by
    have b := around_bound ha p (show 0 ≤ 130*t by positivity)
    linarith only [b,pow_le_pow_left₀ (by positivity : 0 ≤ 0.99+2*(130*t))
      (by linarith : 0.99+2*(130*t) ≤ 261*t) 3,pow_nonneg (by linarith : 0 ≤ t) 3]
  have w : ∑ p ∈ F, workMass n A Q F p (130*t) ≤ 2e7*t^3*∑ p ∈ F, work n A Q F p :=
    reorder (work_nn n A Q F) bound
  have z : ∑ p ∈ F, exceptions n F p (130*t) ≤ 2e7*t^3*
      ((∑ p ∈ F, bad n F p)+(∑ p ∈ F, cubic n F p)) := by
    rw [← sum_add_distrib]
    exact reorder (fun p => add_nonneg (bad_nn n F p) (cubic_nn n F p)) bound
  rw [sum_product]
  simp only [← sum_mul,allowanceAt,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,Nat.cast_ofNat]
  have e := sum_nonneg (s:=F) fun p _ => work_nn n A Q F p
  have f := add_nonneg (sum_nonneg (s:=F) fun p _ => bad_nn n F p)
    (sum_nonneg (s:=F) fun p _ => cubic_nn n F p)
  have u := pow_le_pow_right₀ ht (by decide : 9 ≤ 12)
  have v := pow_nonneg (by linarith : 0 ≤ t) 9
  unfold unitError reserve
  linarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ t^6 by positivity),
    mul_le_mul_of_nonneg_right z (show 0 ≤ t^6 by positivity),mul_le_mul_of_nonneg_right u e,
    mul_le_mul_of_nonneg_right u f,mul_nonneg v e,mul_nonneg v f]

lemma allowance_bound (ht : 1 ≤ t) (hq : dist p q ≤ 10*t) (hn : ¬Ready n A Q F q t) :
    1e9*t^3*√(workMass n A Q F p (120*t)) ≤ allowanceAt n A Q F t p*t^6 := by
  let B := workMass n A Q F p (130*t)
  have hB : 0 ≤ B := mass_nn _ _ _ _ _ _
  have b : workMass n A Q F p (120*t) ≤ B := mass_mono (by rw [dist_self]; linarith)
  apply le_trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt b) (by positivity))
  have e : 1e9*t^3*√B ≤ 5e30*B*t^6 + 5e-14 := by
    have e := sq_nonneg (1e22*t^3*√B-1)
    have l := sq_sqrt hB
    linarith only [e,congrArg (fun z : ℝ => t^6*z) l]
  change _ ≤ (1e31*B+1e-13*exceptions n F p (130*t))*t^6
  by_cases h : Clear n F p (130*t)
  · have u := lt_of_not_ge (show ¬workMass n A Q F q (120*t)*t^6 ≤ 1e-26 from
      fun v => hn ⟨h.restrict q (by linarith),v⟩)
    have v : workMass n A Q F q (120*t) ≤ B := mass_mono (by linarith)
    linarith only [e,u,mul_le_mul_of_nonneg_right v (show 0 ≤ t^6 by positivity),
      mul_nonneg (exception_nn n F p (130*t)) (show 0 ≤ t^6 by positivity)]
  · linarith only [e,mul_le_mul (exception_one h) (one_le_pow₀ ht (n:=6)) zero_le_one
      (exception_nn _ _ _ _),mul_nonneg hB (show 0 ≤ t^6 by positivity)]

lemma small_sum (ha : Apart 0.99 F) (ht : 1 ≤ t) {S : Finset Flag}
    (hs : S ⊆ flags n A Q F t) {g : Flag → ℝ}
    (b : ∀ a ∈ S, |g a| ≤ allowanceAt n A Q F t a.2*t^6) :
    |∑ a ∈ S, g a| ≤ unitError n A Q F t := by
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum b).trans ?_)
  apply le_trans _ (allowance_sum ha _ _ _ ht)
  exact sum_le_sum_of_subset_of_nonneg (fun a h => mem_product.mpr
    ⟨mem_univ _,(flag_mem.mp (hs h)).1⟩) (fun _ _ _ => mul_nonneg (allowance_nn _ _ _ _ _ _) (by positivity))

end Mie
