import Ground.Minus
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

/-- The conventional parity description in main.tex §1.1. -/
theorem conventional_FCC : Λ = {x | ∃ i j k : ℤ, Even (i+j+k) ∧
    x = (Real.sqrt 2)⁻¹ • (!₂[(i:ℝ), (j:ℝ), (k:ℝ)] : E)} := by
  ext x
  constructor
  · rintro ⟨⟨a,b,c⟩,rfl⟩
    exact ⟨b+c,a+c,a+b,⟨a+b+c,by ring⟩,by simp [site,vec]⟩
  · rintro ⟨i,j,k,⟨t,h⟩,rfl⟩
    refine ⟨(t-i,t-j,t-k),?_⟩
    have h₁ : (t-j)+(t-k) = i := by omega
    have h₂ : (t-i)+(t-k) = j := by omega
    have h₃ : (t-i)+(t-j) = k := by omega
    simp only [site,vec,← Int.cast_add,← Int.cast_sub,h₁,h₂,h₃]

lemma primitive (i j k : ℝ) :
    vec i j k = i • site (1,0,0) + j • site (0,1,0) + k • site (0,0,1) := by
  ext a
  fin_cases a <;> simp [site,vec] <;> ring

def periods (Q : Rotation) : AddSubgroup E where
  carrier := Q '' Λ
  zero_mem' := ⟨_,zero_Λ,map_zero Q⟩
  add_mem' := by
    rintro _ _ ⟨_,⟨m,rfl⟩,rfl⟩ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨_,⟨m+n,rfl⟩,by rw [site_add,map_add]⟩
  neg_mem' := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨-v,by simpa using Λ_sub zero_Λ hv,map_neg Q _⟩

theorem period_span (Q : Rotation) : Submodule.span ℝ (periods Q : Set E) = ⊤ := by
  let W := Submodule.span ℝ (periods Q : Set E)
  have m (n : Idx) : Q (site n) ∈ W := Submodule.subset_span
    (show Q (site n) ∈ (periods Q : Set E) from ⟨_,⟨n,rfl⟩,rfl⟩)
  rw [Submodule.eq_top_iff']
  intro v
  obtain ⟨a,b,d,e⟩ := vec_surj (Q.symm v)
  rw [← Q.apply_symm_apply v,← e,primitive,map_add,map_add,map_smul,map_smul,map_smul]
  exact W.add_mem (W.add_mem (W.smul_mem _ (m _)) (W.smul_mem _ (m _))) (W.smul_mem _ (m _))

/-- Every rigid image really is admissible and periodic, with a one-point cell. -/
theorem Rigid.cell {X : Set E} (h : Rigid X) {η : ℝ} (hη : η < 1) :
    Allowed η X ∧ ∃ o, Cell X {o} := by
  obtain ⟨o,Q,rfl⟩ := h
  let Y := (fun y => o + Q y) '' Λ
  have mem (y) : y ∈ Y ↔ y-o ∈ periods Q := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v,hv,by simp⟩
    · rintro ⟨v,hv,e⟩
      exact ⟨v,hv,by simp [e]⟩
  constructor
  · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ hn
    rw [dist_add_left,Q.isometry.dist_eq]
    exact hη.trans_le (Λ_pack hv hw (fun he => hn (by rw [he])))
  refine ⟨o,Finset.singleton_nonempty _,?_,periods Q,period_span Q,?_,?_⟩
  · intro z hz
    rw [Finset.mem_coe,Finset.mem_singleton] at hz
    exact (mem _).mpr (by simp [hz])
  · intro t ht y
    rw [mem,mem,add_sub_right_comm]
    exact ⟨fun hy => by simpa using (periods Q).sub_mem hy ht,
      fun hy => (periods Q).add_mem hy ht⟩
  · intro x hx
    exact ⟨o,⟨Finset.mem_singleton_self _,(mem x).mp hx⟩,
      fun _ h' => Finset.mem_singleton.mp h'.1⟩

/-- Thus the truncation in row and energy discards only zero terms. -/
theorem vanishing {a : Params} (h : Slack a) (γ ε r : ℝ) (hr : 2 ≤ r) :
    plus a γ r = 0 ∧ minus a ε r = 0 := by
  simp only [plus,minus,U_far h (by linarith [h.hr.2] : rad a ≤ r),
    P_zero (by linarith : 1.86 ≤ r),
    bump_zero (Or.inr (by nlinarith : 3 ≤ r^2)) (by linarith)]
  simp

theorem explicit_vanishing (r : ℝ) (hr : 2 ≤ r) : explicitV r = 0 := by
  have u : 1 ≤ (4*(r-1)-0.6)/0.4 := by norm_num; linarith
  simp [explicitV,C,S_one u,bump_zero (Or.inr (by nlinarith : 3 ≤ r^2)) (by linarith)]

end Ground
