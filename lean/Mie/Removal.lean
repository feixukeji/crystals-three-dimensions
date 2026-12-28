import Mie.Field
import Mie.Short

/-! Remove one endpoint at a time, always choosing a shortest remaining
pair. The estimate is uniform over both ranges of exponents. -/
noncomputable section
open scoped Classical
open Ground Finset
namespace Mie
variable {m n c : ℝ} {p q : E} {F : Finset E}

lemma pair_swap (m n : ℝ) (p q : E) : pair m n p q = pair m n q p := by
  simp only [pair,eq_comm (a := p),dist_comm p q]

lemma erase_energy (m n : ℝ) (hp : p ∈ F) :
    energy m n F = energy m n (F.erase p) + ∑ y ∈ F.erase p, pair m n p y := by
  rw [← insert_erase hp]
  simp only [energy,erase_insert (notMem_erase _ _),sum_insert (notMem_erase _ _),
    show pair m n p p = 0 by simp [pair],sum_add_distrib]
  rw [sum_congr (s₁ := F.erase p) (f := fun y => pair m n y p)
    (g := fun y => pair m n p y) rfl (fun y _ => pair_swap m n y p)]
  ring

lemma shortest (h : ¬Apart 0.99 F) :
    ∃ p ∈ F, ∃ q ∈ F, p ≠ q ∧ dist p q < 0.99 ∧ Apart (dist p q) F := by
  have bad : ∃ p ∈ F, ∃ q ∈ F, p ≠ q ∧ dist p q < 0.99 := by
    by_contra! hb
    exact h (fun _ hp _ hq hn => hb _ hp _ hq hn)
  obtain ⟨a,ha,b,hb,hn,hd⟩ := bad
  have hmem : (a,b) ∈ F.offDiag := mem_offDiag.mpr ⟨ha,hb,hn⟩
  obtain ⟨⟨p,q⟩,hpq,hs⟩ := exists_min_image F.offDiag (fun z => dist z.1 z.2) ⟨_,hmem⟩
  obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp hpq
  exact ⟨p,hp,q,hq,ne,lt_of_le_of_lt (hs _ hmem) hd,
    fun x hx y hy he => hs (x,y) (mem_offDiag.mpr ⟨hx,hy,he⟩)⟩

lemma remove_one (s : Steep m n) (h : ¬Apart 0.99 F) :
    ∃ p ∈ F, (F.erase p).Nonempty ∧ energy m n (F.erase p) + 4 ≤ energy m n F := by
  obtain ⟨p,hp,q,hq,ne,hd,hs⟩ := shortest h
  have hm : q ∈ F.erase p := mem_erase.mpr ⟨ne.symm,hq⟩
  refine ⟨p,hp,⟨q,hm⟩,?_⟩
  rw [erase_energy m n hp, add_le_add_iff_left, ← add_sum_erase _ _ hm,pair,ite_eq_right ne]
  have hδ := dist_pos.mpr ne
  have h₁ : dist p q ≤ 1 := by linarith
  have h₂ : dist p q ^ 3 ≤ 1 := pow_le_one₀ hδ.le h₁
  have ha : Apart (dist p q) ((F.erase p).erase q) :=
    hs.mono (fun _ h => mem_of_mem_erase (mem_of_mem_erase h))
  apply le_of_mul_le_mul_right _ (pow_pos hδ 3)
  rw [add_mul]
  linarith only [h₂,short_repulsion s hδ hd.le,field s hδ h₁ ha p]

theorem remove_close (s : Steep m n) (F : Finset E) :
    ∃ S ⊆ F, Apart 0.99 S ∧ (F.Nonempty → S.Nonempty) ∧
      energy m n S + 4 * (F.card - (S.card : ℝ)) ≤ energy m n F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : Apart 0.99 F
    · exact ⟨F,Subset.rfl,h,id,by simp⟩
    obtain ⟨p,hp,hn,hcost⟩ := remove_one s h
    obtain ⟨S,sub,ha,he,hb⟩ := ih _ (erase_ssubset hp)
    refine ⟨S,sub.trans (erase_subset _ _),ha,fun _ => he hn,?_⟩
    have hcard : ((F.erase p).card:ℝ) + 1 = F.card := by
      exact_mod_cast card_erase_add_one hp
    linarith only [hcard,hb,hcost]

def SeparatedBound (m n c : ℝ) : Prop :=
  ∀ F : Finset E, F.Nonempty → Apart 0.99 F → c * F.card ≤ energy m n F

lemma SeparatedBound.nonpos (hb : SeparatedBound m n c) : c ≤ 0 := by
  have ha : Apart 0.99 ({0} : Finset E) := by
    intro p hp q hq ne
    simp at hp hq
    exact (ne (hp.trans hq.symm)).elim
  simpa [energy,pair] using hb _ (singleton_nonempty _) ha

lemma SeparatedBound.penalty (hb : SeparatedBound m n c) (s : Steep m n)
    (hn : F.Nonempty) :
    ∃ S ⊆ F, Apart 0.99 S ∧
      c * F.card + 4 * (F.card - (S.card : ℝ)) ≤ energy m n F := by
  obtain ⟨S,sub,ha,ne,h⟩ := remove_close s F
  have hcard : (S.card : ℝ) ≤ F.card := by exact_mod_cast card_le_card sub
  exact ⟨S,sub,ha,by linarith only [h,hb S (ne hn) ha,
    mul_le_mul_of_nonpos_left hcard hb.nonpos]⟩

theorem SeparatedBound.finite (hb : SeparatedBound m n c) (s : Steep m n) :
    FiniteBound m n c := by
  intro F hn
  obtain ⟨S,sub,_,h⟩ := hb.penalty s hn
  have hcard : (S.card : ℝ) ≤ F.card := by exact_mod_cast card_le_card sub
  linarith

theorem stability (s : Steep m n) : FiniteBound m n (-19) := by
  apply SeparatedBound.finite _ s
  intro F _ hs
  have h := sum_le_sum (s := F) (fun p _ => field s (by norm_num : (0:ℝ)<0.99)
    (by norm_num) hs p)
  rw [sum_const,nsmul_eq_mul,← sum_mul] at h
  unfold energy
  linarith [Nat.cast_nonneg (α := ℝ) F.card]
end Mie
