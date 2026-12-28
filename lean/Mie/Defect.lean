import Mie.RelaxedFit
import Mie.IdealGap

/-! It suffices to charge bad roots, counted cubic roots and the squared
errors of the two directed bond types in the interior. No bond error is
needed at a root within 80 of either kind of defect. -/
noncomputable section
open scoped Classical
open Ground (E)
open Finset
namespace Mie
open Mie.Star
set_option maxHeartbeats 950000

def bondError (x : Shape) (F : Finset E) (p : E) :=
  ∑ q ∈ first F p, (dist p q ^ 2 - targetSq F (a x ^ 2) (inclineSq x) p q)^2

def defect (n : ℝ) (x : Shape) (F : Finset E) (p : E) :=
  bad n F p + cubic n F p + if Clear n F p 80 then bondError x F p else 0

def DefectBound (m n : ℝ) (x : Shape) :=
  ∃ η : ℝ, 0 < η ∧ ∀ F : Finset E, Apart 0.99 F →
    e m n x * F.card + η * ∑ p ∈ F, defect n x F p ≤ energy m n F

variable {m n : ℝ} {F : Finset E} {p : E} {x : Shape}

lemma bondError_nn (x : Shape) (F : Finset E) (p : E) : 0 ≤ bondError x F p :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma defect_roots (n : ℝ) (x : Shape) (F : Finset E) (p : E) :
    bad n F p + cubic n F p ≤ defect n x F p := by
  unfold defect
  split
  · exact le_add_of_nonneg_right (bondError_nn _ _ _)
  · simp

lemma defect_nn (n : ℝ) (x : Shape) (F : Finset E) (p : E) : 0 ≤ defect n x F p :=
  (add_nonneg (bad_nn _ _ _) (cubic_nn _ _ _)).trans (defect_roots _ _ _ _)

lemma clear_of_defect {R : ℝ} (h : ∑ q ∈ around F p R, defect n x F q < 1) : Clear n F p R := by
  have ht (q) (hq : q ∈ around F p R) :=
    (defect_roots n x F q).trans_lt ((single_le_sum (fun y _ => defect_nn n x F y) hq).trans_lt h)
  constructor
  · intro q hq
    by_contra he
    have u := ht q hq
    rw [bad,ite_eq_right he] at u
    linarith [cubic_nn n F q]
  · intro q hq
    have u := ht q hq
    unfold cubic at u ⊢
    split
    · next he => rw [ite_eq_left he] at u; linarith [bad_nn n F q]
    · rfl

def localDefect (n : ℝ) (x : Shape) (F : Finset E) (p : E) :=
  ∑ q ∈ around F p 82, defect n x F q

lemma localDefect_nn (n : ℝ) (x : Shape) (F : Finset E) (p : E) :
    0 ≤ localDefect n x F p := sum_nonneg fun _ _ => defect_nn _ _ _ _

lemma localDefect_fit (h : localDefect n x F p < 1) :
    SquaredFit F p (a x^2) (inclineSq x) (Real.sqrt (localDefect n x F p)) := by
  have hd : Clear n F p 82 := clear_of_defect h
  intro y hy z hz
  have h₂ := (mem_filter.mp hy).2
  have hc : Clear n F y 80 := hd.restrict _ (by linarith)
  have u : bondError x F y ≤ defect n x F y := by
    rw [defect,ite_eq_left hc]
    exact le_add_of_nonneg_left (add_nonneg (bad_nn _ _ _) (cubic_nn _ _ _))
  have v : defect n x F y ≤ localDefect n x F p :=
    single_le_sum (fun q _ => defect_nn n x F q)
      (mem_filter.mpr ⟨(mem_filter.mp hy).1,by linarith⟩)
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt (localDefect_nn _ _ _ _)]
  apply le_trans _ (u.trans v)
  exact single_le_sum (f := fun q => (dist y q ^ 2 - targetSq F (a x^2) (inclineSq x) y q)^2)
    (fun _ _ => sq_nonneg _) hz

theorem defect_controls (s : Steep m n) (hx : NearShape x) (F : Finset E) :
    Controls n F x (fun p => 1e12 * localDefect n x F p) := by
  refine ⟨fun p => mul_nonneg (by norm_num) (localDefect_nn _ _ _ _),?_⟩
  intro p hp h
  have ht : localDefect n x F p < 1 := by linarith
  have hc : Clear n F p 82 := clear_of_defect ht
  have hm : p ∈ around F p 82 := mem_filter.mpr ⟨hp,by norm_num⟩
  refine ⟨hc.1 _ hm,hc.2 _ hm,fun f => ?_⟩
  have hn := localDefect_nn n x F p
  have hs := Real.sq_sqrt hn
  obtain ⟨Q,hQ⟩ := f.relaxed_fit Ground.l12 s hp (hc.restrict _ (by norm_num)) hx
    ⟨Real.sqrt_nonneg _,by nlinarith⟩ (localDefect_fit ht)
  refine ⟨Q,fun i => (hQ i).trans ?_⟩
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,hs,Real.sq_sqrt (by positivity)]
  linarith only [hn]

theorem DefectBound.finite (h : DefectBound m n x) (s : Steep m n) :
    FiniteBound m n (e m n x) := by
  obtain ⟨η,hη,hg⟩ := h
  apply SeparatedBound.finite _ s
  intro F _ ha
  exact (le_add_of_nonneg_right (mul_nonneg hη.le
    (sum_nonneg fun _ _ => defect_nn n x F _))).trans (hg F ha)

theorem DefectBound.frame (h : DefectBound m n x) (s : Steep m n) :
    FrameBound m n (e m n x) x := by
  have hx : NearShape x := by
    obtain ⟨A,Q,hb,rfl⟩ := Hcp.low_enclosed Ground.l12 s
      (((h.finite s).le_crystal s 0).trans (Hcp.ideal_upper s).le)
    exact box_near hb
  obtain ⟨η,hη,hg⟩ := h
  refine ⟨η/5e18,by positivity,fun F ha => ⟨_,defect_controls s hx F,?_⟩⟩
  have hsum : (∑ p ∈ F, localDefect n x F p) ≤ 5e6 * ∑ p ∈ F, defect n x F p :=
    reorder (defect_nn _ _ _) (fun q => by linarith only [around_bound ha q (by norm_num : (0:ℝ)≤82)])
  rw [← mul_sum]
  linarith only [hg F ha,mul_le_mul_of_nonneg_left hsum hη.le]

theorem DefectBound.buffered (h : DefectBound m n x) (s : Steep m n) :
    BufferedGap m n (e m n x) x :=
  (h.frame s).buffered Ground.l12 s (small_min s ((h.finite s).le_crystal s))

theorem of_defect_estimate (h : ∀ m n, Steep m n → ∃ x, DefectBound m n x) :
    Statement :=
  of_frame_estimate fun m n s => (h m n s).imp fun _ g => g.frame s
end Mie
