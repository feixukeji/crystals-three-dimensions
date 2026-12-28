import Mie.Pressure
import Mie.Equator
import Mie.Defect

/-! Use the same two reference lengths at all good roots. The target
chosen at a non-HCP root is immaterial up to the boundary allowance. -/
noncomputable section
open scoped Classical
open Ground (E)
open Finset Real
namespace Mie
open Hcp
set_option maxHeartbeats 950000
variable {m n A Q R : ℝ} {p i j u v k : E} {F : Finset E}

def work (n A Q : ℝ) (F : Finset E) (p : E) :=
  if Good n F p then
    ∑ q ∈ first F p, (dist p q^2-targetSq F A Q p q)^2
  else 0

def border (n : ℝ) (F : Finset E) (p : E) : ℝ := if Clear n F p 80 then 0 else 1
def costBall (n A Q : ℝ) (F : Finset E) (p : E) :=
  (∑ q ∈ around F p 2, work n A Q F q) + lip n^2 * border n F p

lemma work_nn (n A Q : ℝ) (F : Finset E) (p : E) : 0 ≤ work n A Q F p := by
  unfold work
  split
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

lemma border_nn (n : ℝ) (F : Finset E) (p : E) : 0 ≤ border n F p := by
  unfold border; split <;> norm_num

lemma ball_nn (n A Q : ℝ) (F : Finset E) (p : E) : 0 ≤ costBall n A Q F p :=
  add_nonneg (sum_nonneg fun _ _ => work_nn _ _ _ _ _) (mul_nonneg (sq_nonneg _) (border_nn _ _ _))

lemma work_defect (h : nearBox A Q) (hp : p ∈ F) :
    defect n (shape A Q) F p ≤ bad n F p + cubic n F p + work n A Q F p := by
  rw [defect]
  split
  · next e =>
    have t := shape_sq h
    have eq : inclineSq (shape A Q) = Q := by unfold inclineSq; rw [t.1,t.2]; ring
    rw [bondError,eq,t.1,work,ite_eq_left (e.1.self hp (by norm_num))]
  · exact add_le_add le_rfl (work_nn _ _ _ _ _)

def exceptions (n : ℝ) (F : Finset E) (p : E) (R : ℝ) :=
  ∑ q ∈ around F p R, (bad n F q + cubic n F q)

lemma exception_nn (n : ℝ) (F : Finset E) (p : E) (R : ℝ) : 0 ≤ exceptions n F p R :=
  sum_nonneg fun _ _ => add_nonneg (bad_nn _ _ _) (cubic_nn _ _ _)

lemma exception_one {R : ℝ} (hd : ¬Clear n F p R) : 1 ≤ exceptions n F p R := by
  by_cases h : Deep n F p R
  · obtain ⟨q,hq,he⟩ := not_forall.mp (fun h' => hd ⟨h,h'⟩) |>.imp fun _ => not_imp.mp
    have e : cubic n F q = 1 := by unfold cubic at *; split <;> simp_all
    apply le_trans _ (single_le_sum (fun y _ => add_nonneg (bad_nn n F y) (cubic_nn n F y)) hq)
    linarith only [e,bad_nn n F q]
  exact (shallow h).trans (sum_le_sum fun _ _ => le_add_of_nonneg_right (cubic_nn _ _ _))

lemma border_total (n : ℝ) (ha : Apart 0.99 F) :
    ∑ p ∈ F, border n F p ≤ 4.5e6 * ((∑ p ∈ F, bad n F p) + ∑ p ∈ F, cubic n F p) := by
  rw [← sum_add_distrib]
  refine le_trans ?_ (reorder (R := 80) (fun q => add_nonneg (bad_nn n F q) (cubic_nn n F q))
    (fun q => by linarith only [around_bound ha q (by norm_num : (0:ℝ) ≤ 80)]))
  apply sum_le_sum
  intro p _
  rw [border]
  split
  · exact sum_nonneg (fun _ _ => add_nonneg (bad_nn _ _ _) (cubic_nn _ _ _))
  · next hn => exact exception_one hn

lemma ball_total (n A Q : ℝ) (ha : Apart 0.99 F) :
    ∑ p ∈ F, costBall n A Q F p ≤ 130*(∑ p ∈ F, work n A Q F p) +
      lip n^2 * ∑ p ∈ F, border n F p := by
  simp only [costBall,sum_add_distrib,← mul_sum]
  exact add_le_add (reorder (work_nn _ _ _ _) (fun q =>
    by linarith only [around_bound ha q (by norm_num : (0:ℝ) ≤ 2)])) le_rfl

lemma target_choice (F : Finset E) (A Q : ℝ) (p q : E) :
    targetSq F A Q p q = A ∨ targetSq F A Q p q = Q := by unfold targetSq; split <;> simp

lemma lip_small (s : Steep m n) : lip n ≤ 5e-25 := by
  linarith only [second_small s,mul_le_mul_of_nonneg_right s.2.1 (lip_nn n)]

lemma second_slope (s : Steep m n) (h : nearBox A Q) :
    0 ≤ slopeV m n (A+Q) ∧ slopeV m n (A+Q) ≤ lip n := by
  have hz : 1.999 ≤ A+Q := by linarith [h.1,h.2.2.1]
  have t := slope_bound s (by linarith : 1 ≤ A+Q)
  exact ⟨t.1,t.2.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (by norm_num) hz (by linarith [s.npos] : -(n/2) ≤ 0)) (sq_nonneg n))⟩

lemma work_fit (s : Steep m n) (h : BoxMin m n A Q) (hd : Deep n F p 5) :
    SquaredFit F p A Q (min 0.00001 (√(costBall n A Q F p))) := by
  intro y hy z hz
  have g := hd.local_error y hy
  have e := edge_sq ⟨(delta_bounds s).1.le,(delta_bounds s).2⟩ g
    (first_mem.mp hz).1.2 ((edge_first (first_mem.mp hz).1.2).mp hz)
  have u := h.compressed s (target_choice F A Q y z)
  apply le_min
  · rw [abs_le]; constructor <;> linarith only [abs_le.mp e,(delta_bounds s).2,u.2.1,u.2.2.1,lip_small s]
  apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
  rw [sq_abs,sq_sqrt (ball_nn _ _ _ _ _)]
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (border_nn n F p)))
  apply le_trans _ (single_le_sum (fun q _ => work_nn n A Q F q) hy)
  have hg := hd y (mem_filter.mpr ⟨(mem_filter.mp hy).1,by linarith [(mem_filter.mp hy).2]⟩)
  rw [work,ite_eq_left hg]
  exact single_le_sum (f := fun z => (dist y z^2-targetSq F A Q y z)^2) (fun _ _ => sq_nonneg _) hz

lemma shallow_fit (s : Steep m n) (h : BoxMin m n A Q) (hd : Deep n F p 5)
    (hn : ¬ Clear n F p 80) :
    ∃ ε, (0 ≤ ε ∧ ε ≤ 0.000001) ∧ LocalError ε F p ∧
      ε^2 ≤ 4*costBall n A Q F p ∧ |A+Q-2| ≤ √(costBall n A Q F p) := by
  let w := √(costBall n A Q F p)
  have hw : 0 ≤ w := sqrt_nonneg _
  have b : lip n ≤ w := by
    apply (sq_le_sq₀ (lip_nn n) hw).mp
    rw [show w^2 = costBall n A Q F p from sq_sqrt (ball_nn _ _ _ _ _),costBall,border,
      ite_eq_right hn,mul_one]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => work_nn _ _ _ _ _)
  let ε := min (δ n) (2*w)
  have he : 0 ≤ ε := le_min (delta_bounds s).1.le (by positivity)
  refine ⟨ε,⟨he,(min_le_left _ _).trans (delta_bounds s).2⟩,?_,?_,?_⟩
  · intro y hy z hz
    apply le_min (hd.local_error y hy z hz)
    have t := (work_fit s h hd y hy z hz).trans (min_le_right _ w)
    have u := h.compressed s (target_choice F A Q y z)
    have e : |dist y z-1| ≤ |dist y z^2-1| := by
      rw [show dist y z^2-1 = (dist y z-1)*(dist y z+1) by ring,abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [le_abs_self (dist y z+1),dist_nonneg (x:=y) (y:=z)])
    exact e.trans (abs_le.mpr (by constructor <;> linarith only [abs_le.mp t,u.2.1,u.2.2.1,b,hw]))
  · have g := pow_le_pow_left₀ he (show ε ≤ 2*w from min_le_right _ _) 2
    rw [mul_pow,show w^2 = costBall n A Q F p from sq_sqrt (ball_nn _ _ _ _ _)] at g
    linarith only [g]
  · have a := h.compressed s (T := A) (.inl rfl)
    have q := h.compressed s (T := Q) (.inr rfl)
    change |A+Q-2| ≤ w
    rw [abs_le]; constructor <;> linarith only [a.2.1,a.2.2.1,q.2.1,q.2.2.1,b,hw]

end Mie
