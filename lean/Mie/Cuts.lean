import Mie.Period
import Mie.Cubes

/-! Finite free samples from any period group, with all interactions retained. -/
noncomputable section
open scoped Classical
open Ground Finset Filter Topology
namespace Mie
variable {X : Set E} {F : Finset E} {m n c : ℝ}

namespace Tiling
variable (t : Tiling X F)

def cut (k : ℕ) : Finset E :=
  (F ×ˢ cube k).image (fun z => z.1 + t.shift z.2)

lemma inj (k : ℕ) : Set.InjOn (fun z : E × Idx => z.1 + t.shift z.2)
    (↑(F ×ˢ cube k)) := by
  rintro ⟨p,i⟩ hp ⟨q,j⟩ hq h
  let a : ↥F := ⟨p,(mem_product.mp hp).1⟩
  let b : ↥F := ⟨q,(mem_product.mp hq).1⟩
  have e : t.label (a,i) = t.label (b,j) := by
    apply Subtype.ext; rw [t.point,t.point]; exact h
  exact congrArg (fun z : ↥F × Idx => (z.1.val,z.2)) (t.label.injective e)

lemma sum_cut (k : ℕ) (f : E → ℝ) :
    ∑ p ∈ t.cut k, f p = ∑ p ∈ F, ∑ j ∈ cube k, f (p+t.shift j) := by
  rw [cut,sum_image (t.inj k),sum_product]

lemma card_cut (k : ℕ) : (t.cut k).card = F.card * (cube k).card := by
  rw [cut,card_image_iff.mpr (t.inj k),card_product]

lemma inhabited (k : ℕ) : (t.cut k).Nonempty := by
  rw [← card_pos,card_cut]
  exact Nat.mul_pos (card_pos.mpr t.nonempty) (by exact_mod_cast cube_pos k)

lemma mono : Monotone t.cut := by
  intro i j h
  apply image_mono
  intro z hz
  simp only [mem_product,mem_cube] at *
  exact ⟨hz.1, by omega⟩

lemma union : (⋃ k, (t.cut k : Set E)) = X := by
  ext p
  simp only [Set.mem_iUnion,mem_coe,cut,mem_image,mem_product]
  constructor
  · rintro ⟨k,⟨q,j⟩,⟨hq,_⟩,rfl⟩
    simpa only [t.point] using (t.label (⟨q,hq⟩,j)).property
  · intro hp
    obtain ⟨⟨q,j⟩,e⟩ := t.label.surjective ⟨p,hp⟩
    obtain ⟨k,hk⟩ := cube_exhaust j
    exact ⟨k,(q,j),⟨q.property,hk⟩,(t.point q j).symm.trans (congrArg Subtype.val e)⟩

lemma pair_shift (s : Steep m n) (p q : E) (i j : Idx) :
    pair m n (p+t.shift i) (q+t.shift j) = pair m n p (q+t.shift (j-i)) := by
  rw [pair_eq s,pair_eq s,map_sub,← add_sub_assoc,← dist_add_right (a := p) (b := q+t.shift j-t.shift i) (c := t.shift i),
    sub_add_cancel]

lemma expansion (s : Steep m n) (k : ℕ) :
    energy m n (t.cut k) / (t.cut k).card =
    (∑ p ∈ F, ∑ q ∈ F, (∑ i ∈ cube k, ∑ j ∈ cube k, pair m n p (q+t.shift (j-i))) /
      (cube k).card) / 2 / F.card := by
  simp only [energy,t.sum_cut,t.pair_shift s,card_cut,Nat.cast_mul]
  have e (p : E) :
      (∑ i ∈ cube k, ∑ q ∈ F, ∑ j ∈ cube k, pair m n p (q+t.shift (j-i))) =
      ∑ q ∈ F, ∑ i ∈ cube k, ∑ j ∈ cube k, pair m n p (q+t.shift (j-i)) :=
    sum_comm
  simp_rw [e, ← sum_div]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma limit_row (s : Steep m n) (p : E) :
    Tendsto (fun k => ∑ q ∈ F, (∑ i ∈ cube k, ∑ j ∈ cube k, pair m n p (q+t.shift (j-i))) /
      (cube k).card) atTop (𝓝 (row m n X p)) := by
  rw [t.row_eq s]
  have aux (q : E) := cube_average (f := fun j => pair m n p (q+t.shift j)) (t.fiber s p q)
  have hl := tendsto_finsetSum F (fun q _ => aux q)
  exact hl

theorem limit (s : Steep m n) :
    Tendsto (fun k => energy m n (t.cut k) / (t.cut k).card) atTop
      (𝓝 (perParticle m n X F)) := by
  have hl := ((tendsto_finsetSum F (fun p _ => t.limit_row s p)).div_const 2).div_const (F.card : ℝ)
  exact hl.congr' (Eventually.of_forall (fun k => (t.expansion s k).symm))

end Tiling

theorem Periodic.exhaustion (hp : Periodic X F) (s : Steep m n) :
    ∃ S : ℕ → Finset E, Monotone S ∧ (∀ k, (S k).Nonempty) ∧
      (⋃ k, (S k : Set E)) = X ∧
      Tendsto (fun k => energy m n (S k) / (S k).card) atTop (𝓝 (perParticle m n X F)) := by
  obtain ⟨t⟩ := hp.tiling
  exact ⟨t.cut,t.mono,t.inhabited,t.union,t.limit s⟩

theorem FiniteBound.periodic (hf : FiniteBound m n c) (s : Steep m n) (hp : Periodic X F) :
    c ≤ perParticle m n X F := by
  obtain ⟨S,_,hn,_,ht⟩ := hp.exhaustion s
  apply ge_of_tendsto ht
  exact Eventually.of_forall fun k =>
    (le_div_iff₀ (by exact_mod_cast card_pos.mpr (hn k) : (0:ℝ) < (S k).card)).mpr (hf _ (hn k))

end Mie
