import Mie.HCP

/-! The two cosets of the HCP lattice indexed independently of the shape.
The two integer entries of a shell are nine times the horizontal and
vertical contributions to ideal squared length. -/
noncomputable section
open scoped Classical
open Ground Finset
namespace Mie
namespace Hcp

abbrev Index := Bool × Idx
def point (x : Shape) (i : Index) : E :=
  (if i.1 then d x else 0) + node x i.2.1 i.2.2.1 i.2.2.2
def parity (i : Index) : ℤ := if i.1 then 1 else 0
def hor (i : Index) :=
  let a := 3*i.2.1 + parity i
  let b := 3*i.2.2.1 + parity i
  a^2+a*b+b^2
def ver (i : Index) := 6*(2*i.2.2.2+parity i)^2

lemma hor_nn (i : Index) : 0 ≤ hor i := by
  unfold hor; dsimp
  nlinarith [sq_nonneg (3*i.2.1+parity i+ (3*i.2.2.1+parity i))]
lemma ver_nn (i : Index) : 0 ≤ ver i := by unfold ver; positivity

lemma norm_sq (x : Shape) (i : Index) :
    9 * ‖point x i‖^2 = a x ^ 2 * hor i + b x ^ 2 * ver i := by
  obtain ⟨b,i,j,k⟩ := i
  cases b <;> simp [point,parity,hor,ver,offset_sq,node_sq] <;> ring

lemma ideal_sq (i : Index) : 9 * ‖point 0 i‖^2 = hor i + (ver i : ℝ) := by
  simpa [a,b] using norm_sq 0 i

lemma node_eq (x : Shape) {i j k l r s : ℤ}
    (he : node x i j k = node x l r s) : i = l ∧ j = r ∧ k = s := by
  have h : node x (i-l) (j-r) (k-s) = 0 := by
    rw [← sub_eq_zero.mpr he]
    unfold node; simp only [sub_smul]; abel
  have e := node_sq x (i-l) (j-r) (k-s)
  rw [h,norm_zero] at e
  let A : ℝ := ((i-l:ℤ):ℝ)
  let B : ℝ := ((j-r:ℤ):ℝ)
  let C : ℝ := ((k-s:ℤ):ℝ)
  have hp : 0 ≤ A^2 + A*B + B^2 := by nlinarith [sq_nonneg (A+B)]
  have hz : A^2 + A*B + B^2 = 0 := by
    by_contra ne
    have ht := mul_pos (pow_pos (a_pos x) 2) (lt_of_le_of_ne hp (Ne.symm ne))
    have hu : 0 ≤ 8/3 * (Mie.b x)^2 * C^2 := by positivity
    change 0^2 = a x ^ 2 * (A^2+A*B+B^2) + 8/3 * Mie.b x ^2 * C^2 at e
    linarith
  have hi : A = 0 := by nlinarith [sq_nonneg (A+B)]
  have hj : B = 0 := by nlinarith [sq_nonneg (A+B)]
  have hk : C = 0 := by
    change 0^2 = a x ^ 2 * (A^2+A*B+B^2) + 8/3 * Mie.b x ^2 * C^2 at e
    by_contra ne
    rw [hz] at e
    linarith [mul_pos (pow_pos (b_pos x) 2) (sq_pos_of_ne_zero ne)]
  simpa [A,B,C,sub_eq_zero] using And.intro hi (And.intro hj hk)

lemma point_inj (x : Shape) : Function.Injective (point x) := by
  have mix (i j k l r s : ℤ) : d x + node x i j k ≠ node x l r s := by
    intro e
    have h₁ : node x i j k ∈ lat x := ⟨_,_,_,rfl⟩
    have h₂ : node x l r s ∈ lat x := ⟨_,_,_,rfl⟩
    exact offset_out x (by simpa [← e] using (lat x).sub_mem h₂ h₁)
  rintro ⟨b,i,j,k⟩ ⟨c,l,r,s⟩ h
  cases b <;> cases c <;> simp [point] at h
  · simp [node_eq x h]
  · exact (mix _ _ _ _ _ _ h.symm).elim
  · exact (mix _ _ _ _ _ _ h).elim
  · simp [node_eq x h]

lemma point_range (x : Shape) : Set.range (point x) = P x := by
  ext p
  constructor
  · rintro ⟨⟨b,i,j,k⟩,rfl⟩
    cases b
    · exact Or.inl ⟨i,j,k,by simp [point,node]⟩
    · exact Or.inr ⟨_,⟨i,j,k,rfl⟩,rfl⟩
  · rintro (⟨i,j,k,rfl⟩|⟨_,⟨i,j,k,rfl⟩,rfl⟩)
    · exact ⟨(false,i,j,k),by simp [point,node]⟩
    · exact ⟨(true,i,j,k),rfl⟩

def label (x : Shape) : Index ≃ P x :=
  Equiv.ofBijective (fun i => ⟨point x i,by rw [← point_range]; exact ⟨i,rfl⟩⟩)
    ⟨fun _ _ e => point_inj x (congrArg Subtype.val e),by
      rintro ⟨p,hp⟩
      obtain ⟨i,rfl⟩ := (show p ∈ Set.range (point x) from (point_range x).symm ▸ hp)
      exact ⟨i,rfl⟩⟩

def term (m n : ℝ) (x : Shape) (i : Index) := V m n ‖point x i‖

theorem series {m n : ℝ} (s : Steep m n) (x : Shape) :
    HasSum (term m n x) (2 * e m n x) := by
  have h : Summable (fun q : P x => pair m n 0 q) :=
    ((P_periodic x).summable s 0).of_norm_bounded (fun _ => (Real.norm_eq_abs _).le)
  have h' := (label x).hasSum_iff.mpr h.hasSum
  rw [e,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),row]
  refine h'.congr_fun (fun i => ?_)
  simp [pair_eq s,term,show ∀ i, (label x i : E) = point x i from fun _ => rfl]
end Hcp
end Mie
