import Mie.Bulk

/-! A self-stress on one HCP star reduces both parts of the ideal
squared-distance-three shell and the vertical return to first bonds.
An inclined triangle also uses a horizontal bond in the next layer. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Ground (E)
open Ground.Star Finset
namespace Mie.Star
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
variable {A Q a b c : ℝ}

def capEdge (i j : I) := ¬ i < 6 ∧ ¬ j < 6 ∧ D true i j = 9
instance (i j : I) : Decidable (capEdge i j) := by unfold capEdge; infer_instance

def sideWeight (a b c : ℝ) (i j : I) :=
  if D true i j = 24 then a/3 else if D true i j = 27 then
    (if i < 6 ∧ j < 6 then b/2 else c/2) else 0

def crossEdge (i j : I) := ¬ (i < 6 ↔ j < 6) ∧ D true i j = 9
instance (i j : I) : Decidable (crossEdge i j) := by unfold crossEdge; infer_instance

def capWeight (a c : ℝ) := 2*c-4*a/9

def residual (a b c : ℝ) (i j : I) :=
  sideWeight a b c i j - (if capEdge i j then capWeight a c/2 else 0) -
    if crossEdge i j then c/2 else 0

def rootWeight (a b c : ℝ) (i : I) :=
  if i < 6 then 3*b+2*c else 4*a/3

lemma residual_sym (a b c : ℝ) (i j : I) : residual a b c i j = residual a b c j i := by
  have s : ∀ i j, (capEdge i j ↔ capEdge j i) ∧ (crossEdge i j ↔ crossEdge j i) := by decide +kernel
  simp only [residual,sideWeight,symmetric true i j,(show i < 6 ∧ j < 6 ↔ j < 6 ∧ i < 6 from and_comm),
    (s i j).1,(s i j).2]

set_option maxHeartbeats 7500000 in
lemma link_equilibrium (a b c : ℝ) (x : Shape) (i : I) :
    2 • (∑ j, residual a b c i j • (step x i-step x j)) =
      rootWeight a b c i • step x i := by
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ,residual,sideWeight,capEdge,crossEdge,capWeight,D,dist1,rootWeight,
      step,d,Fin.reduceLT] <;> module

def sqChange (y z : I → E) (i j : I) := dist (z i) (z j)^2 - dist (y i) (y j)^2
def rootChange (y z : I → E) (i : I) := ‖z i‖^2 - ‖y i‖^2
def capChange (y z : I → E) :=
  ∑ i, ∑ j, if capEdge i j then sqChange y z i j/2 else 0

def crossChange (y z : I → E) :=
  ∑ i, ∑ j, if crossEdge i j then sqChange y z i j/2 else 0

lemma length_split (y z : E) : ‖z‖^2-‖y‖^2 = 2*⟪y,z-y⟫+‖z-y‖^2 := by
  rw [norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm z y]
  ring

lemma link_split (x : Shape) (z : I → E) (a b c : ℝ) :
    let y := step x
    let e := fun i => z i-y i
    (∑ i, ∑ j, sideWeight a b c i j * sqChange y z i j) =
    capWeight a c * capChange y z + c * crossChange y z + (∑ i, rootWeight a b c i*rootChange y z i) +
    (∑ i, ∑ j, residual a b c i j * dist (e i) (e j)^2) -
    ∑ i, rootWeight a b c i * ‖e i‖^2 := by
  intro y e
  let r := residual a b c
  have t (i j) : sideWeight a b c i j * sqChange y z i j =
      capWeight a c * (if capEdge i j then sqChange y z i j/2 else 0) +
      c * (if crossEdge i j then sqChange y z i j/2 else 0) +
      2*r i j*⟪y i-y j,e i⟫ + 2*r j i*⟪y j-y i,e j⟫ + r i j * dist (e i) (e j)^2 := by
    have eq : sqChange y z i j =
        2*(⟪y i-y j,e i⟫+⟪y j-y i,e j⟫) + dist (e i) (e j)^2 := by
      rw [sqChange,dist_eq_norm_sub,dist_eq_norm_sub,length_split,
        show z i-z j-(y i-y j) = e i-e j by unfold e; abel,inner_sub_right,
        ← neg_sub (y i) (y j),inner_neg_left,dist_eq_norm_sub]
      ring
    rw [eq]
    unfold r
    rw [residual_sym _ _ _ j i,residual]
    split_ifs <;> ring
  have u (i) : (∑ j, 2*r i j*⟪y i-y j,e i⟫) = rootWeight a b c i*⟪y i,e i⟫ := by
    have h := congrArg (fun v : E => ⟪v,e i⟫) (link_equilibrium a b c x i)
    simp only [two_smul,inner_add_left,sum_inner,real_inner_smul_left] at h
    rw [← h]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold y r
    ring
  have v : (∑ i, ∑ j, 2*r j i*⟪y j-y i,e j⟫) = ∑ i, rootWeight a b c i*⟪y i,e i⟫ := by
    rw [sum_comm]; exact sum_congr rfl (fun i _ => u i)
  have w (i) : rootWeight a b c i*rootChange y z i =
      2*(rootWeight a b c i*⟪y i,e i⟫)+rootWeight a b c i*‖e i‖^2 := by
    unfold rootChange e; rw [length_split]; ring
  simp only [t,w,sum_add_distrib,← mul_sum,u,v,capChange,crossChange]
  unfold r; ring

lemma link_bound (x : Shape) (z : I → E) {B : ℝ} (hB : 0 ≤ B)
    (ha : |a| ≤ 5e-25) (hb : |b| ≤ 5e-25) (hc : |c| ≤ 5e-25)
    (he : ∀ i, ‖z i-step x i‖ ≤ 12000*Real.sqrt B) :
    capWeight a c * capChange (step x) z + c * crossChange (step x) z +
      (∑ i, rootWeight a b c i*rootChange (step x) z i) - 1e-10*B ≤
      ∑ i, ∑ j, sideWeight a b c i j * sqChange (step x) z i j := by
  let e := fun i => z i-step x i
  have l (i j) : -1.2e-15*B ≤ residual a b c i j * dist (e i) (e j)^2 := by
    have d : dist (e i) (e j) ≤ 24000*Real.sqrt B := by
      unfold e
      linarith only [dist_le_norm_add_norm (e i) (e j),he i,he j]
    have t := pow_le_pow_left₀ dist_nonneg d 2
    rw [mul_pow,Real.sq_sqrt hB] at t
    have r : -2e-24 ≤ residual a b c i j := by
      unfold residual sideWeight capWeight
      split_ifs <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc]
    linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg (dist (e i) (e j))),t,hB]
  have u (i) : rootWeight a b c i * ‖e i‖^2 ≤ 5e-16*B := by
    have t := pow_le_pow_left₀ (norm_nonneg _) (he i) 2
    rw [mul_pow,Real.sq_sqrt hB] at t
    have r : rootWeight a b c i ≤ 3e-24 := by
      unfold rootWeight; split <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc]
    unfold e
    linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg ‖z i-step x i‖),t,hB]
  have lo := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => l i j
  have hi := sum_le_sum (s := univ) fun i _ => u i
  simp only [e,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat] at lo hi
  rw [link_split]
  linarith only [lo,hi,hB]

end Mie.Star
