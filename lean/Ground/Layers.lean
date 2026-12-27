import Ground.FirstSheet
import Ground.Stack

/-! Stacking the first complete sheet and exhausting the packing. -/
noncomputable section
open scoped Classical
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

variable {X : Set E} {c : Chart}

lemma Sheet.levels (s : Sheet c X) (p : Packing X) (t : Twelve X) (n : ℤ) :
    ∃ i j : ℝ, Sheet (c.shift i j n) X := by
  have move (m : ℤ) (hm : ∃ i j : ℝ, Sheet (c.shift i j m) X)
      (r : ℤ) (hr : r = 1 ∨ r = -1) :
      ∃ i j : ℝ, Sheet (c.shift i j (m+r : ℤ)) X := by
    obtain ⟨i,j,h⟩ := hm
    obtain ⟨l,_,u⟩ := h.next p t (r := r) (by exact_mod_cast hr)
    refine ⟨i+l,j+l,?_⟩
    have e : (c.shift i j m).shift l l r = c.shift (i+l) (j+l) (m+r : ℤ) := by
      change (⟨(c.shift i j m).pt l l r,c.Q⟩ : Chart) = _
      rw [Chart.shift_pt, Int.cast_add]
      rfl
    rwa [← e]
  induction n using Int.induction_on with
  | zero => exact ⟨0,0,by simpa [Chart.shift]⟩
  | succ m ih => exact move _ ih 1 (Or.inl rfl)
  | pred m ih => exact move _ ih (-1) (Or.inr rfl)

def Chart.layer (c : Chart) : Set E := (fun y => c.o + c.Q y) '' TriPlane

lemma Chart.mem_layer {x : E} : x ∈ c.layer ↔
    ∃ a b : ℤ, c.pt (3*a) (3*b) 0 = x := by
  simp [layer,TriPlane,pt]

/-- The covering radius in the plane forces any point less than one level
away from a complete sheet to belong to that sheet. -/
lemma Sheet.capture {i j k : ℝ} (s : Sheet c X) (p : Packing X)
    (hy : c.pt i j k ∈ X) (hk : k^2 < 1) : c.pt i j k ∈ c.layer := by
  obtain ⟨a,b,rfl,rfl,rfl⟩ := (s.cover p hy).resolve_right (fun h => hk.not_ge h.1)
  exact Chart.mem_layer.mpr ⟨a,b,rfl⟩

lemma Sheet.decompose (s : Sheet c X) (p : Packing X) (t : Twelve X) :
    ∃ A : Set (Set E), X = ⋃₀ A ∧ A.Pairwise Disjoint ∧
      ∀ Y ∈ A, ∃ x : E, ∃ Q : Rotation, Y = (fun y => x + Q y) '' TriPlane := by
  choose i j h using s.levels p t
  let f (n : ℤ) := c.shift (i n) (j n) n
  let Y (n : ℤ) := (f n).layer
  refine ⟨Set.range Y,Set.Subset.antisymm ?_ ?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,b,k,rfl⟩ := c.surj x
    let n := ⌊k⌋
    have hn : (k-n)^2 < 1 := by
      have lo : (n:ℝ) ≤ k := Int.floor_le _
      have hi : k < n+1 := Int.lt_floor_add_one _
      nlinarith
    have e : (f n).pt (a-i n) (b-j n) (k-n) = c.pt a b k := by
      simp [f,Chart.shift_pt]
    refine Set.mem_sUnion.mpr ⟨Y n,⟨n,rfl⟩,?_⟩
    rw [← e]
    exact (h n).capture p (by rw [e]; exact hx) hn
  · intro x hx
    obtain ⟨_,⟨n,rfl⟩,hy⟩ := Set.mem_sUnion.mp hx
    obtain ⟨a,b,rfl⟩ := Chart.mem_layer.mp hy
    exact h n a b
  · rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,b,rfl⟩ := Chart.mem_layer.mp hx
    obtain ⟨d,e,he⟩ := Chart.mem_layer.mp hy
    simp only [f,Chart.shift_pt,add_zero] at he
    exact hne (congrArg Y (Int.cast_injective (c.inj he).2.2.symm))
  · rintro _ ⟨n,rfl⟩
    exact ⟨(f n).o,(f n).Q,rfl⟩

theorem layers : L12 → Stars → Layers := by
  intro H B X p t
  rcases X.eq_empty_or_nonempty with rfl|hne
  · exact ⟨∅,by simp⟩
  obtain ⟨c,s⟩ := first_sheet H B p t hne
  exact s.decompose p t

end Ground
