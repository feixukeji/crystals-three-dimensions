import Mie.Imports
import Mie.Statement
import Ground.Lattice

noncomputable section
open scoped Classical
open Ground Finset
namespace Mie

variable {m n : ℝ} {X : Set E} {F : Finset E}

lemma Steep.npos (s : Steep m n) : 0 < n := by linarith [s.2.1]
lemma Steep.mpos (s : Steep m n) : 0 < m := s.npos.trans s.1

lemma pair_eq (s : Steep m n) (p q : E) : pair m n p q = V m n (dist p q) := by
  by_cases h : p = q
  · simp [pair,h,V,Real.zero_rpow (neg_ne_zero.mpr s.mpos.ne'),
      Real.zero_rpow (neg_ne_zero.mpr s.npos.ne')]
  · simp [pair,h]

/-- Integer coordinates for a general cell. The shift map need not be orthogonal. -/
structure Tiling (X : Set E) (F : Finset E) where
  shift : Idx →+ E
  label : (↥F × Idx) ≃ X
  point : ∀ (p : F) j, (label (p,j) : E) = p.val + shift j
  nonempty : F.Nonempty
  decay : ∀ r : ℝ, 3 < r → ∀ p : E, Summable fun j => ‖shift j - p‖ ^ (-r)

private def triples : Idx ≃+ (Fin 3 → ℤ) where
  toFun j := ![j.1,j.2.1,j.2.2]
  invFun f := (f 0,f 1,f 2)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' j k := by ext i; fin_cases i <;> rfl

private lemma discrete_periods (G : Submodule ℤ E)
    (hg : ∀ t ∈ G, ∀ y, y + t ∈ X ↔ y ∈ X)
    (hn : X.Nonempty) (hs : ∃ ρ : ℝ, 0 < ρ ∧ Allowed ρ X) : DiscreteTopology G := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨ρ,hρ,h⟩ := hs
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have e : ({x} : Set G) = Metric.ball x ρ := by
    ext y
    rw [Set.mem_singleton_iff, Metric.mem_ball]
    constructor
    · rintro rfl; simpa
    · intro hd
      by_contra ne
      have d := h ((hg _ y.property p).mpr hp) ((hg _ x.property p).mpr hp)
        (fun e => ne (Subtype.ext (add_left_cancel e)))
      simp only [dist_add_left] at d
      exact d.not_ge hd.le
  rw [e]
  exact Metric.isOpen_ball

theorem Periodic.tiling (c : Periodic X F) : Nonempty (Tiling X F) := by
  obtain ⟨⟨hne,hs,G,sp,hg,rep⟩,sep⟩ := c
  let D := AddSubgroup.toIntSubmodule G
  let : DiscreteTopology D := discrete_periods D hg (Set.Nonempty.mono hs hne.to_set) sep
  let : IsZLattice ℝ D := ⟨sp⟩
  have rk : Module.finrank ℤ D = 3 := by
    rw [ZLattice.rank ℝ D]; exact finrank_euclideanSpace_fin
  let b := (Module.finBasis ℤ D).reindex (finCongr rk)
  let T : Idx ≃+ D := triples.trans b.equivFun.symm.toAddEquiv
  let f : Idx →+ E := D.subtype.toAddMonoidHom.comp T.toAddMonoidHom
  have mem (i) : f i ∈ G := (T i).property
  let g : (↥F × Idx) → X := fun z =>
    ⟨z.1.val + f z.2, (hg _ (mem z.2) _).mpr (hs z.1.property)⟩
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨p,i⟩ ⟨q,j⟩ h
      have e : p.val + f i = q.val + f j := congrArg Subtype.val h
      have pq : p = q := by
        apply Subtype.ext
        apply (rep _ (g (p,i)).property).unique
        · exact ⟨p.property, by simpa [g] using mem i⟩
        · exact ⟨q.property, by change (p.val + f i) - q.val ∈ G; rw [e]; simpa using mem j⟩
      subst q
      rw [T.injective (show T i = T j from Subtype.ext (add_left_cancel e))]
    · intro y
      obtain ⟨p,⟨hp,ht⟩,_⟩ := rep y y.property
      obtain ⟨i,hi⟩ := T.surjective ⟨_,ht⟩
      refine ⟨(⟨p,hp⟩,i),Subtype.ext ?_⟩
      change p + (T i : E) = y.val
      rw [hi]; exact add_sub_cancel _ _
  refine ⟨f, Equiv.ofBijective g bij, fun _ _ => rfl, hne, ?_⟩
  intro r hr p
  have u := ZLattice.summable_norm_sub_rpow D (-r) (by rw [rk]; push_cast; linarith) p
  exact T.toEquiv.summable_iff.mpr u

namespace Tiling
variable (t : Tiling X F)

lemma fiber (s : Steep m n) (p q : E) :
    Summable (fun j => pair m n p (q + t.shift j)) := by
  simp_rw [pair_eq s, dist_comm p, dist_eq_norm_sub, show ∀ j,
    q + t.shift j - p = t.shift j - (p-q) from fun j => by abel, V]
  exact (((t.decay m (by linarith [s.1,s.2.1]) _).mul_left n).sub
    ((t.decay n (by linarith [s.2.1]) _).mul_left m)).div_const _

include t in
lemma summable (s : Steep m n) (p : E) :
    Summable (fun q : X => |pair m n p q|) := by
  rw [← t.label.summable_iff]
  apply (summable_prod_of_nonneg (f := fun z : (↥F × Idx) => |pair m n p (t.label z)|)
    (fun _ => abs_nonneg _)).mpr
  refine ⟨fun q => ?_, (hasSum_fintype _).summable⟩
  simp only [t.point]
  exact (t.fiber s p q).abs

lemma row_eq (s : Steep m n) (p : E) :
    row m n X p = ∑ q ∈ F, ∑' j, pair m n p (q + t.shift j) := by
  have sm : Summable (fun q : X => pair m n p q) :=
    (t.summable s p).of_norm_bounded (fun _ => (Real.norm_eq_abs _).le)
  rw [row, ← t.label.tsum_eq]
  refine (t.label.summable_iff.mpr sm).tsum_prod.trans ?_
  rw [tsum_fintype]
  simp only [Function.comp_apply,t.point]
  exact Finset.sum_coe_sort F (fun q : E => ∑' j, pair m n p (q + t.shift j))
end Tiling

lemma Periodic.summable (c : Periodic X F) (s : Steep m n) (p : E) :
    Summable (fun q : X => |pair m n p q|) := c.tiling.some.summable s p
end Mie
