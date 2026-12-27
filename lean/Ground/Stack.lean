import Ground.Caps
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

open Finset
variable {X : Set E} {c : Chart} {r : ℝ}

lemma Sheet.caps (s : Sheet c X) (p : Packing X) (t : Twelve X)
    (hr : r = 1 ∨ r = -1) : Cap c X r 1 ∨ Cap c X r (-1) := by
  obtain ⟨F,hF,e⟩ := t c.o s.center
  have ht (y) (hy : y ∈ F) : Touch c X y := by rw [← mem_coe,e] at hy; exact hy
  have sub : F ⊆ (edges.image (c.node 0) ∪ side F c 1) ∪ side F c (-1) := by
    intro y hy
    obtain ⟨i,j,k,rfl⟩ := c.surj y
    have h := ht _ hy
    rcases s.cover p h.1 with ⟨a,b,rfl,rfl,rfl⟩|⟨h',_⟩
    · refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(3*a,3*b),?_,?_⟩))
      · have q : planeQ (3*a,3*b) = 9 := by
          have d := c.ds0 (3*a) (3*b) 0
          rw [h.2,D] at d
          unfold planeQ; dsimp
          apply Int.cast_injective (α := ℝ); push_cast; linarith
        exact (small_code _ q.le).2 q
      · simp [Chart.node]
    · rcases le_total 0 k with hk|hk
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨hy,i,j,k,rfl,by nlinarith⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,i,j,k,rfl,by nlinarith⟩)
  have cnt := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have edge := card_image_le (s := edges) (f := c.node 0)
  have he : edges.card = 6 := by decide
  have le (k : ℝ) (h : k = 1 ∨ k = -1) : (side F c k).card ≤ 3 := by
    by_cases b : 3 ≤ (side F c k).card
    · exact (has_cap p s h ht b).1
    · omega
  have up := le 1 (Or.inl rfl)
  have dn := le (-1) (Or.inr rfl)
  exact (has_cap p s hr ht (by rcases hr with rfl|rfl <;> omega)).2

lemma collide : ∀ l ∈ ({1,-1} : Finset ℤ), ∀ a ∈ tri l,
    ∃ b ∈ tri (-l), a ≠ b ∧ ¬ Spaced a b := by decide +kernel

lemma force_cap (s : Sheet c X) (p : Packing X) (t : Twelve X)
    (hr : r = 1 ∨ r = -1) {l : ℤ} (hl : l = 1 ∨ l = -1) {a : XY}
    (ha : a ∈ tri l) (hy : c.node r a ∈ X) : Cap c X r l := by
  have no : ¬ Cap c X r (-l) := by
    intro bad
    obtain ⟨b,hb,n,h⟩ := collide l (by simp [hl]) a ha
    apply h
    apply node_sep p hy (bad b hb)
    intro eq
    have u := c.inj eq
    exact n (Prod.ext (Int.cast_injective u.1) (Int.cast_injective u.2.1))
  have hc := s.caps p t hr
  rcases hl with rfl|rfl
  · exact hc.resolve_right no
  · rw [neg_neg] at no; exact hc.resolve_left no

lemma Sheet.grow (s : Sheet c X) (p : Packing X) (t : Twelve X)
    (hr : r = 1 ∨ r = -1) {l : ℤ} (hl : l = 1 ∨ l = -1)
    (hy : c.pt l l r ∈ X) :
    c.pt (l+3) l r ∈ X ∧ c.pt (l-3) l r ∈ X ∧
    c.pt l (l+3) r ∈ X ∧ c.pt l (l-3) r ∈ X := by
  have h := force_cap s p t hr hl (a := (l,l)) (by simp [tri]) hy
  have f := force_cap (s.shift l 0) p t hr hl (a := (-2*l,l)) (by simp [tri])
    (by simp [Chart.node,Chart.shift_pt, show 3*(l:ℝ) + -(2*l) = l by ring,hy])
  have g := force_cap (s.shift 0 l) p t hr hl (a := (l,-2*l)) (by simp [tri])
    (by simp [Chart.node,Chart.shift_pt, show 3*(l:ℝ) + -(2*l) = l by ring,hy])
  have a := h (-2*l,l) (by simp [tri])
  have b := h (l,-2*l) (by simp [tri])
  have d := f (l,l) (by simp [tri])
  have e := g (l,l) (by simp [tri])
  rcases hl with rfl|rfl <;> norm_num [Chart.node,Chart.shift_pt] at * <;> tauto

lemma Sheet.next (s : Sheet c X) (p : Packing X) (t : Twelve X)
    (hr : r = 1 ∨ r = -1) :
    ∃ l : ℤ, (l = 1 ∨ l = -1) ∧ Sheet (c.shift l l r) X := by
  obtain ⟨l,hl,h⟩ : ∃ l : ℤ, (l = 1 ∨ l = -1) ∧ Cap c X r l := by
    rcases s.caps p t hr with h|h
    · exact ⟨1,Or.inl rfl,h⟩
    · exact ⟨-1,Or.inr rfl,h⟩
  let M (i j : ℤ) := c.pt (l + 3*i) (l + 3*j) r ∈ X
  have move (i j : ℤ) (m : M i j) :
      M (i+1) j ∧ M (i-1) j ∧ M i (j+1) ∧ M i (j-1) := by
    have u := (s.shift i j).grow p t hr hl
      (by simpa [Chart.shift_pt,add_comm,M] using m)
    simp only [Chart.shift_pt,zero_add] at u
    unfold M
    push_cast
    ring_nf at u ⊢
    exact u
  refine ⟨l,hl,fun i j => ?_⟩
  rw [Chart.shift_pt,add_zero]
  change M i j
  induction i using Int.induction_on generalizing j with
  | succ i ih => exact (move _ _ (ih j)).1
  | pred i ih => exact (move _ _ (ih j)).2.1
  | zero =>
    induction j using Int.induction_on with
    | succ j ih => exact (move _ _ ih).2.2.1
    | pred j ih => exact (move _ _ ih).2.2.2
    | zero => simpa [M,Chart.node] using h (l,l) (by simp [tri])

end Ground
