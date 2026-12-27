import Ground.Statement

noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1500000

variable (V : Finset E)

def Unit (V : Finset E) := ∀ v ∈ V, ‖v‖ = 1
def Gap (V : Finset E) := ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
  ⟪u,v⟫ = 1/2 ∨ ⟪u,v⟫ ≤ 0.2062
def links (V : Finset E) (u : E) := V.filter fun v => ⟪u,v⟫ = 1/2

theorem inner_gap (un : Unit V)
    (g : (V : Set E).Pairwise (fun u v => dist u v = 1 ∨ 1.26 ≤ dist u v)) :
    Gap V := by
  intro u hu v hv e
  have h : dist u v ^ 2 = 2-2*⟪u,v⟫ := by
    rw [dist_eq_norm_sub,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
      inner_sub_right,real_inner_comm u v,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      un u hu,un v hv]
    ring
  rcases g hu hv e with d|d
  · left; rw [d] at h; linarith
  · right; nlinarith

lemma dot (u v : E) : ⟪u,v⟫ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  simp [mul_comm]

lemma posPower (n : ℕ) (f : E → ℝ) :
    0 ≤ ∑ u ∈ V, ∑ v ∈ V, f u * f v * ⟪u,v⟫^n := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero,mul_one,← mul_sum,← sum_mul]
    exact mul_self_nonneg _
  | succ n ih =>
    have step (u v : E) :
        f u*f v*⟪u,v⟫^(n+1) = ∑ i, (f u*u i)*(f v*v i)*⟪u,v⟫^n := by
      rw [pow_succ,mul_assoc (f u) (f v),← mul_assoc (f v),← mul_assoc,
        dot u v,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    simp_rw [step]
    simp_rw [sum_comm (s := V) (t := univ)]
    exact sum_nonneg fun i _ => ih (fun u => f u * u i)

lemma moment (n : ℕ) : 0 ≤ ∑ u ∈ V, ∑ v ∈ V, ⟪u,v⟫^n := by
  simpa using posPower V n (fun _ => 1)

lemma second (un : Unit V) (card : V.card = 12) :
    48 ≤ ∑ u ∈ V, ∑ v ∈ V, ⟪u,v⟫^2 := by
  let M := fun i j : Fin 3 => ∑ u ∈ V, u i * u j
  have diag : ∑ i, M i i = 12 := by
    unfold M
    rw [sum_comm]
    simp_rw [← dot]
    calc
      _ = ∑ _u ∈ V, (1:ℝ) := by
        apply sum_congr rfl
        intro u hu
        rw [real_inner_self_eq_norm_sq,un _ hu,one_pow]
      _ = _ := by simp [card]
  have expand (u v : E) :
      ⟪u,v⟫^2 = ∑ i, ∑ j, (u i*u j)*(v i*v j) := by
    rw [dot,pow_two,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have e : ∑ u ∈ V, ∑ v ∈ V, ⟪u,v⟫^2 = ∑ i, ∑ j, M i j ^ 2 := by
    simp_rw [expand,sum_comm (s := V) (t := univ),← mul_sum,← sum_mul]
    simp only [M,pow_two]
  rw [e]
  calc
    _ = ∑ _i : Fin 3, (16:ℝ) := by norm_num
    _ ≤ ∑ i, ∑ j, M i j ^ 2 := by
      have h : 48 ≤ ∑ i, M i i ^ 2 := by
        have k := sum_nonneg (s := (univ : Finset (Fin 3)))
          (fun i _ => sq_nonneg (M i i - 4))
        simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,diag] at k
        norm_num at k
        linarith
      norm_num
      exact le_trans h (sum_le_sum fun i _ => single_le_sum
        (f := fun j => M i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

def testPoly (t : ℝ) := (t+2/3)^2*(t-0.2062)

lemma highDegree (un : Unit V) (card : V.card = 12) (g : Gap V) :
    ∃ u ∈ V, 4 ≤ (links V u).card := by
  by_contra! H
  have upper (u) (hu : u ∈ V) :
      ∑ v ∈ V, testPoly ⟪u,v⟫ ≤ testPoly 1 + 3*testPoly (1/2) := by
    have d : (links V u).card ≤ 3 := Nat.le_of_lt_succ (H _ hu)
    calc
      _ ≤ ∑ v ∈ V, ((if v=u then testPoly 1 else 0) +
          (if ⟪u,v⟫=1/2 then testPoly (1/2) else 0)) := by
        apply sum_le_sum
        intro v hv
        by_cases e : v = u
        · subst v
          norm_num [real_inner_self_eq_norm_sq,un u hu]
        rw [if_neg e]
        split
        · next h => rw [h,zero_add]
        · next h =>
            have t := (g u hu v hv (Ne.symm e)).resolve_left h
            exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
              (sub_nonpos.mpr t)) (by simp)
      _ = testPoly 1 + ((links V u).card:ℝ)*testPoly (1/2) := by
        rw [sum_add_distrib,sum_ite_eq',if_pos hu,← sum_filter,sum_const,nsmul_eq_mul]
        rfl
      _ ≤ _ := by
        have : ((links V u).card:ℝ) ≤ 3 := by exact_mod_cast d
        unfold testPoly
        linarith
  have s := sum_le_sum upper
  have expand (t : ℝ) : testPoly t =
      t^3 + (4/3-0.2062)*t^2 + (4/9-4/3*0.2062)*t^1 - 4/9*0.2062 := by
    unfold testPoly; ring
  simp_rw [expand,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card,nsmul_eq_mul] at s
  push_cast at s
  linarith [moment V 1,second V un card,moment V 3]
end Ground.Star
