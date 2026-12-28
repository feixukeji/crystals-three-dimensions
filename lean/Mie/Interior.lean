import Mie.Cuts
import Mie.Removal

/-! A fixed finite pattern occurs in at least one copy per interior cell.
This converts finite penalties to bulk strict inequalities. -/
noncomputable section
open scoped Classical
open Ground Finset Filter Topology
namespace Mie
variable {m n c : ℝ} {X : Set E} {F : Finset E} {p q : E}

namespace Tiling
variable (t : Tiling X F)

lemma sub (k : ℕ) : (t.cut k : Set E) ⊆ X :=
  Set.Subset.trans (Set.subset_iUnion (fun i => (t.cut i : Set E)) k) t.union.subset

lemma covers {p : E} (h : p ∈ X) : ∃ k, p ∈ t.cut k :=
  Set.mem_iUnion.mp (t.union.symm ▸ h : p ∈ ⋃ k, (t.cut k : Set E))

lemma contains {B : Set E} (hb : B.Finite) (hx : B ⊆ X) : ∃ k, B ⊆ (t.cut k : Set E) := by
  induction B, hb using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert p B _ _ ih =>
    obtain ⟨i,hi⟩ := t.covers (hx (Set.mem_insert p B))
    obtain ⟨j,hj⟩ := ih (Set.Subset.trans (Set.subset_insert p B) hx)
    exact ⟨max i j,Set.insert_subset (t.mono (le_max_left _ _) hi)
      (fun _ h => t.mono (le_max_right _ _) (hj h))⟩

lemma translate {i : Idx} {r k : ℕ} (hr : r ≤ k) (hi : i ∈ innerBox k r)
    (hp : p ∈ t.cut r) : p + t.shift i ∈ t.cut k := by
  obtain ⟨⟨y,j⟩,hm,rfl⟩ := mem_image.mp hp
  obtain ⟨hy,hj⟩ := mem_product.mp hm
  have hd := cube_add hj (show i ∈ cube (k-r) from hi)
  rw [Nat.add_sub_of_le hr] at hd
  exact mem_image.mpr ⟨(y,j+i),mem_product.mpr ⟨hy,hd⟩,by simp [map_add,add_assoc]⟩

lemma invariant (i : Idx) (p : E) : p+t.shift i ∈ X ↔ p ∈ X := by
  have add (y) (hy : y ∈ X) (j : Idx) : y+t.shift j ∈ X := by
    obtain ⟨k,hk⟩ := t.covers hy
    obtain ⟨r,hr⟩ := cube_exhaust j
    exact t.sub (r+k) (t.translate (by omega)
      (by simpa [innerBox] using hr) hk)
  exact ⟨fun h => by simpa using add _ h (-i), fun h => add _ h i⟩

lemma inject (p : E) : Function.Injective fun j => p + t.shift j := by
  obtain ⟨y,hy⟩ := t.nonempty
  intro i j e
  have eq : t.label (⟨y,hy⟩,i) = t.label (⟨y,hy⟩,j) := by
    apply Subtype.ext
    rw [t.point,t.point,add_left_cancel e]
  exact congrArg Prod.snd (t.label.injective eq)

lemma bulk_penalty (s : Steep m n) (r : ℕ) (a : ℝ)
    (hp : ∀ k, r ≤ k → c * (t.cut k).card + a * (innerBox k r).card ≤ energy m n (t.cut k)) :
    c + a / F.card ≤ perParticle m n X F := by
  have hf : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr t.nonempty
  have hl := ((proportion r).const_mul (a / F.card)).const_add c
  rw [mul_one] at hl
  apply le_of_tendsto_of_tendsto hl (t.limit s)
  filter_upwards [eventually_ge_atTop r] with k hk
  have h := hp k hk
  simp only [t.card_cut,Nat.cast_mul] at h ⊢
  have ht := cube_pos k
  rw [le_div_iff₀ (mul_pos hf ht)]
  convert h using 1
  field_simp

end Tiling

private lemma cover_edges {I : Finset Idx} {f g : Idx → E} {S T : Finset E}
    (hf : Function.Injective f) (hg : Function.Injective g) (sub : S ⊆ T)
    (hm : ∀ i ∈ I, f i ∈ T ∧ g i ∈ T) (u : ∀ i ∈ I, f i ∉ S ∨ g i ∉ S) :
    I.card ≤ 2 * (T.card - S.card) := by
  have l : (I.filter (fun i => f i ∉ S)).card ≤ (T \ S).card := by
    apply card_le_card_of_injOn f _ hf.injOn
    intro i hi
    exact mem_sdiff.mpr ⟨(hm i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have r : (I.filter (fun i => ¬f i ∉ S)).card ≤ (T \ S).card := by
    apply card_le_card_of_injOn g _ hg.injOn
    intro i hi
    obtain ⟨hi,ne⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨(hm i hi).2,(u i hi).resolve_left ne⟩
  rw [← card_sdiff_of_subset sub,← card_filter_add_card_filter_not (s := I) (fun i => f i ∉ S)]
  omega

theorem SeparatedBound.strict (hb : SeparatedBound m n c) (s : Steep m n)
    (hc : Periodic X F) (bad : ¬Apart 0.99 X) :
    c + 2 / F.card ≤ perParticle m n X F := by
  obtain ⟨t⟩ := hc.tiling
  have ex : ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ dist p q < 0.99 := by
    by_contra! h
    exact bad (fun _ hp _ hq ne => h _ hp _ hq ne)
  obtain ⟨p,hp,q,hq,ne,hd⟩ := ex
  obtain ⟨r,hr⟩ := t.contains (Set.finite_singleton q |>.insert p)
    (Set.insert_subset hp (Set.singleton_subset_iff.mpr hq))
  apply t.bulk_penalty s r
  intro k hk
  obtain ⟨S,sub,ha,h⟩ := hb.penalty s (t.inhabited k)
  have bnd : (innerBox k r).card ≤ 2 * ((t.cut k).card - S.card) := by
    refine cover_edges (t.inject p) (t.inject q) sub (fun i hi => ?_) ?_
    · exact ⟨t.translate hk hi (hr (by simp)),t.translate hk hi (hr (by simp))⟩
    · intro i _
      by_contra! he
      have hne : p+t.shift i ≠ q+t.shift i := fun e => ne (add_right_cancel e)
      exact hd.not_ge (by simpa only [dist_add_right] using ha he.1 he.2 hne)
  have h' : ((innerBox k r).card : ℝ) ≤ 2 * (((t.cut k).card - S.card : ℕ) : ℝ) := by
    exact_mod_cast bnd
  rw [Nat.cast_sub (card_le_card sub)] at h'
  linarith only [h',h]

lemma SeparatedBound.equality_apart (hb : SeparatedBound m n c) (s : Steep m n)
    (hc : Periodic X F) (he : perParticle m n X F = c) : Apart 0.99 X := by
  by_contra h
  have u := hb.strict s hc h
  have hf : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hc.1.1
  linarith [show (0:ℝ) < 2 / F.card by positivity]
end Mie
