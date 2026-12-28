import Mie.Axes

noncomputable section
open scoped RealInnerProductSpace
open Ground (E)
namespace Mie

/-- A pair of opposite vertices, given by their midpoint and half-axis. -/
structure Axis where
  c : E
  v : E

namespace Axis

def of (p q : E) : Axis := ⟨(1/2:ℝ) • (p+q),(1/2:ℝ) • (p-q)⟩
def plus (a : Axis) := a.c + a.v
def minus (a : Axis) := a.c - a.v

@[simp] lemma plus_of (p q : E) : (of p q).plus = p := by simp only [of,plus]; module
@[simp] lemma minus_of (p q : E) : (of p q).minus = q := by simp only [of,minus]; module

lemma length (p q : E) : dist p q ^ 2 = 4 * ‖(of p q).v‖^2 := by
  simp only [dist_eq_norm_sub,of,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

def four (a b : Axis) :=
  dist a.plus b.plus ^ 2 + dist a.plus b.minus ^ 2 +
    dist a.minus b.plus ^ 2 + dist a.minus b.minus ^ 2

lemma double_sum (a b : Axis) :
    four a b = 4 * (‖a.v‖^2 + ‖b.v‖^2 + ‖a.c-b.c‖^2) := by
  simp only [four,plus,minus,dist_eq_norm_sub,← real_inner_self_eq_norm_sq,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  ring

/-- The exact cancellation of squared lengths needed for the second shell. -/
theorem octa_identity (a b c : Axis) :
    dist a.plus a.minus ^ 2 + dist b.plus b.minus ^ 2 + dist c.plus c.minus ^ 2 =
      (four a b + four b c + four c a) / 2 -
        2*(‖a.c-b.c‖^2 + ‖b.c-c.c‖^2 + ‖c.c-a.c‖^2) := by
  have h (a : Axis) : dist a.plus a.minus ^ 2 = 4*‖a.v‖^2 := by
    rw [dist_eq_norm_sub,show a.plus-a.minus = (2:ℝ) • a.v by unfold plus minus; module,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  rw [h,h,h,double_sum,double_sum,double_sum]
  ring

def Accurate (a b : Axis) (L : ℝ) : Prop :=
  |dist a.plus b.plus ^ 2 - 1| ≤ L ∧ |dist a.plus b.minus ^ 2 - 1| ≤ L ∧
  |dist a.minus b.plus ^ 2 - 1| ≤ L ∧ |dist a.minus b.minus ^ 2 - 1| ≤ L

variable {a b c : Axis} {L : ℝ}

lemma Accurate.symm (h : Accurate a b L) : Accurate b a L := by
  unfold Accurate
  rw [dist_comm b.plus a.plus,dist_comm b.plus a.minus,dist_comm b.minus a.plus,
    dist_comm b.minus a.minus]
  exact ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩

lemma Accurate.cross (h : Accurate a b L) : |⟪a.v,b.v⟫| ≤ L/2 := by
  have id : dist a.plus b.minus ^ 2 + dist a.minus b.plus ^ 2 -
      dist a.plus b.plus ^ 2 - dist a.minus b.minus ^ 2 = 8*⟪a.v,b.v⟫ := by
    simp only [plus,minus,dist_eq_norm_sub,← real_inner_self_eq_norm_sq,inner_add_left,
      inner_add_right,inner_sub_left,inner_sub_right,real_inner_comm a.v b.v]
    ring
  simp only [Accurate,abs_le] at *
  constructor <;> linarith

lemma Accurate.proj (h : Accurate a b L) : |⟪a.v,a.c-b.c⟫| ≤ L/2 := by
  have id : dist a.plus b.plus ^ 2 + dist a.plus b.minus ^ 2 -
      dist a.minus b.plus ^ 2 - dist a.minus b.minus ^ 2 = 8*⟪a.v,a.c-b.c⟫ := by
    simp only [plus,minus,dist_eq_norm_sub,← real_inner_self_eq_norm_sq,inner_add_left,
      inner_add_right,inner_sub_left,inner_sub_right,real_inner_comm a.v a.c,real_inner_comm a.v b.c]
    ring
  simp only [Accurate,abs_le] at *
  constructor <;> linarith

lemma midpoints (ha : Axes a.v b.v c.v) (ab : Accurate a b L)
    (bc : Accurate b c L) (ca : Accurate c a L) :
    ‖a.c-b.c‖^2 ≤ 4*L^2 := by
  apply ha.center_bound ab.proj
  · rw [← neg_sub b.c a.c,inner_neg_right,abs_neg]
    exact ab.symm.proj
  · rw [show a.c-b.c = (c.c-b.c) - (c.c-a.c) by abel,inner_sub_right]
    exact (abs_sub _ _).trans ((add_le_add bc.symm.proj ca.proj).trans_eq (by ring))

lemma sum_control (ha : Axes a.v b.v c.v) (ab : Accurate a b L) (bc : Accurate b c L)
    (ca : Accurate c a L) : |‖a.v‖^2+‖b.v‖^2-1| ≤ L+4*L^2 := by
  have he := double_sum a b
  unfold four at he
  have t := midpoints ha ab bc ca
  simp only [Accurate,abs_le] at ab ⊢
  constructor <;> linarith [sq_nonneg ‖a.c-b.c‖,sq_nonneg L]

lemma recover (ha : Axes a.v b.v c.v) (ab : Accurate a b L) (bc : Accurate b c L)
    (ca : Accurate c a L) : |4*‖a.v‖^2-2| ≤ 6*(L+4*L^2) := by
  have h₁ := abs_le.mp (sum_control ha ab bc ca)
  have h₂ := abs_le.mp (sum_control ha.cycle bc ca ab)
  have h₃ := abs_le.mp (sum_control ha.cycle.cycle ca ab bc)
  rw [abs_le]; constructor <;> linarith

end Axis
end Mie
