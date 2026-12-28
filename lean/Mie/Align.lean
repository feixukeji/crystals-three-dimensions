import Mie.Turns
noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E Rotation)
open Ground.Star
namespace Mie.Star
set_option maxHeartbeats 1000000

/-- Correct the prescribed parallel projection and rescale the residual
to make the result a unit vector. -/
private lemma adjust {a x y : E} {d : ℝ} (ha : ⟪a,a⟫ = 1) (hy : ⟪y,y⟫ ≤ 0.36)
    (hx : ⟪x,a-x⟫ = 0) (h : ⟪y,a-x⟫ = 0) (hd : ‖x-y‖ ≤ d) (hu : d ≤ 0.001) :
    ∃ b : E, ⟪b,b⟫ = 1 ∧ dist a b ≤ 2.6*d ∧
      ∀ p : E, ⟪p,a-x⟫ = 0 → ⟪p,b⟫ = ⟪p,y⟫ := by
  let r := Real.sqrt (1-‖y‖^2)
  rw [real_inner_self_eq_norm_sq] at hy
  have hr : r^2 = 1-‖y‖^2 := Real.sq_sqrt (by linarith)
  have hl : 0.8 ≤ r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
  have hn : 0 ≤ d := (norm_nonneg _).trans hd
  have he : ‖a-x‖^2 = 1-‖x‖^2 := by
    rw [inner_sub_right,real_inner_comm] at hx
    rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,ha]
    linarith only [hx]
  have hxy : |‖x‖-‖y‖| ≤ d := (abs_norm_sub_norm_le x y).trans hd
  have ub : ‖x‖ + ‖y‖ ≤ 1.201 := by nlinarith [(abs_le.mp hxy).2,norm_nonneg y]
  have diff : |‖a-x‖-r| ≤ 1.6*d := by
    have e : (‖a-x‖-r)*(‖a-x‖+r) = (‖y‖-‖x‖)*(‖x‖+‖y‖) := by linarith
    have m := congrArg abs e
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [norm_nonneg (a-x)] : 0 ≤ ‖a-x‖+r),
      abs_sub_comm ‖y‖,abs_of_nonneg (by positivity : 0 ≤ ‖x‖+‖y‖)] at m
    have j := mul_le_mul hxy ub (by positivity) hn
    linarith only [m,j,mul_le_mul_of_nonneg_left
      (show 0.8 ≤ ‖a-x‖+r by linarith [norm_nonneg (a-x)]) (abs_nonneg (‖a-x‖-r)),hn]
  have hp : 0 < ‖a-x‖ := by linarith [(abs_le.mp diff).1]
  let t := r/‖a-x‖
  have eq : t*‖a-x‖ = r := div_mul_cancel₀ _ hp.ne'
  refine ⟨y+t • (a-x),?_,?_,?_⟩
  · have ht : t^2*‖a-x‖^2 = r^2 := by rw [← mul_pow,eq]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm y (a-x),h,real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    linarith only [ht,hr]
  · rw [dist_eq_norm_sub,show a-(y+t • (a-x)) = x-y+(1-t) • (a-x) by module]
    apply (norm_add_le _ _).trans
    have hmul : |1-t| * ‖a-x‖ = |‖a-x‖-r| := by
      rw [← show (1-t)*‖a-x‖ = ‖a-x‖-r by rw [sub_mul,one_mul,eq],abs_mul,abs_of_nonneg (norm_nonneg _)]
    rw [norm_smul,Real.norm_eq_abs,hmul]
    linarith
  · intro p h
    rw [inner_add_right,real_inner_smul_right,h,mul_zero,add_zero]

private lemma fix_second {a b : E} {t : ℝ} (ht : t ≤ 0.000001) (aa : ⟪a,a⟫ = 1)
    (bb : ⟪b,b⟫ = 1) (ab : |⟪a,b⟫-1/2| ≤ 2.1*t) :
    ∃ B : E, ⟪B,B⟫ = 1 ∧ ⟪a,B⟫ = 1/2 ∧ dist b B ≤ 6*t := by
  let x := ⟪a,b⟫ • a
  let y := (1/2:ℝ) • a
  have h : ⟪a,b-x⟫ = 0 := by unfold x; rw [inner_sub_right,real_inner_smul_right,aa]; ring
  have e : ‖a‖ = 1 := by rw [real_inner_self_eq_norm_sq] at aa; nlinarith [norm_nonneg a]
  have u : ‖x-y‖ ≤ 2.1*t := by
    unfold x y
    rw [← sub_smul,norm_smul,e,mul_one,Real.norm_eq_abs]; exact ab
  obtain ⟨B,hB,d,g⟩ := adjust bb (x := x) (y := y)
    (by unfold y; rw [real_inner_smul_left,real_inner_smul_right,aa]; norm_num)
    (by rw [show x = ⟪a,b⟫ • a from rfl,real_inner_smul_left]; unfold x at h; rw [h,mul_zero])
    (by unfold y; rw [real_inner_smul_left,h,mul_zero]) u (by linarith)
  exact ⟨B,hB,by rw [g a h]; unfold y; rw [real_inner_smul_right,aa]; ring,
    by linarith [(abs_nonneg _).trans ab]⟩

private lemma fix_third {a B c : E} {t : ℝ} (ht : t ≤ 0.000001)
    (aa : ⟪a,a⟫ = 1) (bb : ⟪B,B⟫ = 1) (ab : ⟪a,B⟫ = 1/2) (cc : ⟪c,c⟫ = 1)
    (ac : |⟪a,c⟫-1/2| ≤ 2.1*t) (bc : |⟪B,c⟫-1/2| ≤ 8.1*t) :
    ∃ C : E, ⟪C,C⟫ = 1 ∧ ⟪a,C⟫ = 1/2 ∧ ⟪B,C⟫ = 1/2 ∧ dist c C ≤ 54*t := by
  let r := (4*⟪a,c⟫ - 2*⟪B,c⟫)/3
  let s := (4*⟪B,c⟫ - 2*⟪a,c⟫)/3
  let x := r • a + s • B
  let y := (1/3:ℝ) • (a+B)
  have h₁ : ⟪a,c-x⟫ = 0 := by
    simp only [x,r,s,inner_sub_right,inner_add_right,real_inner_smul_right,aa,ab]; ring
  have h₂ : ⟪B,c-x⟫ = 0 := by
    simp only [x,r,s,inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_comm a B,bb,ab]
    ring
  have l : ‖a‖ = 1 := by rw [real_inner_self_eq_norm_sq] at aa; nlinarith [norm_nonneg a]
  have m : ‖B‖ = 1 := by rw [real_inner_self_eq_norm_sq] at bb; nlinarith [norm_nonneg B]
  have u : ‖x-y‖ ≤ 20.4*t := by
    rw [show x-y = (r-1/3) • a + (s-1/3) • B by unfold x y; module]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,l,m,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs]
    have hr : |r-1/3| ≤ 8.2*t := by
      rw [abs_le]; unfold r; constructor <;> linarith [abs_le.mp ac,abs_le.mp bc]
    have hs : |s-1/3| ≤ 12.2*t := by
      rw [abs_le]; unfold s; constructor <;> linarith [abs_le.mp ac,abs_le.mp bc]
    linarith
  have he : ⟪a,y⟫ = 1/2 ∧ ⟪B,y⟫ = 1/2 := by
    simp only [y,real_inner_smul_right,inner_add_right,real_inner_comm a B,ab,aa,bb]
    norm_num
  obtain ⟨C,hC,d,g⟩ := adjust cc (x := x) (y := y)
    (by rw [show y = (1/3:ℝ) • (a+B) from rfl,real_inner_smul_left,inner_add_left];
        unfold y at he; rw [he.1,he.2]; norm_num)
    (by unfold x at h₁ h₂ ⊢; rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,h₁,h₂]; ring)
    (by unfold y; rw [real_inner_smul_left,inner_add_left,h₁,h₂]; ring) u (by linarith)
  exact ⟨C,hC,(g a h₁).trans he.1,(g B h₂).trans he.2,by linarith [(abs_nonneg _).trans ac]⟩

theorem Gram.frame {h : Bool} {v : I → E} {t : ℝ} (g : Gram h v t) :
    ∃ (Q : Rotation) (B C : E), dist (v 1) B ≤ 6*t ∧ dist (v 6) C ≤ 54*t ∧
      ∀ i j k, Q (Ground.vec i j k) = i • v 0 + j • B + k • C := by
  obtain ⟨B,hB,aB,dB⟩ := fix_second g.hi (g.unit 0) (g.unit 1)
    (g.edge _ _ (by cases h <;> decide))
  have hx : |⟪B,v 6⟫-1/2| ≤ 8.1*t := by
    have hc : ‖v 6‖ = 1 := by
      have e := g.unit 6
      rw [real_inner_self_eq_norm_sq] at e
      nlinarith [norm_nonneg (v 6)]
    have u := abs_real_inner_le_norm (v 1-B) (v 6)
    rw [inner_sub_left,hc,mul_one,← dist_eq_norm_sub] at u
    have w := abs_le.mp (g.edge 1 6 (by cases h <;> decide))
    rw [abs_le]; constructor <;> linarith only [abs_le.mp u,dB,w]
  obtain ⟨C,hC,aC,bC,dC⟩ := fix_third g.hi (g.unit 0) hB aB (g.unit 6)
    (g.edge _ _ (by cases h <;> decide)) hx
  obtain ⟨Q,q⟩ := makeFrame (g.unit 0) hB hC aB bC aC
  exact ⟨Q,B,C,dB,dC,q⟩
end Mie.Star
