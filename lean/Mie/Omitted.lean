import Mie.Atlas

/-! The threshold depends on the reference distance. An actual pair
that is missed by every active label forces enough weighted cost
to pay for all pairs from its distance onwards. -/
noncomputable section
open scoped Classical
open Ground (E Rotation)
open Finset Real Filter
namespace Mie
open Mie.Star Hcp
set_option maxHeartbeats 1100000
variable {m n A Q : ℝ} {F : Finset E} {p q : E} {U : Rotation} {i : Index}

lemma norm_distant (hi : i ∉ remainderSet) : 1.91*scale i ≤ ‖point 0 i‖ := by
  have e : (33:ℝ) ≤ hor i + (ver i:ℝ) := by
    exact_mod_cast (le_of_not_gt (mt (remainder_iff i).2 hi))
  unfold scale; rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤1.91)]
  apply max_le <;> nlinarith [ideal_sq i,norm_nonneg (point 0 i)]

lemma close_reference (h : nearBox A Q) (hi : i ∈ remainderSet) :
    ‖point (shape A Q) i‖ ≤ 1.89 := by
  have d : (hor i:ℝ)+(ver i:ℝ) ≤ 32 := by
    have e := (remainder_iff i).1 hi
    exact_mod_cast (show hor i+ver i ≤ 32 by omega)
  have e : ‖point 0 i‖ ≤ 1.886 := by nlinarith [ideal_sq i]
  linarith [(norm_comparison h i).2]

lemma located_length {x : Shape} :
    |dist p q - ‖point x i‖| ≤ dist q (p+U (point x i)) := by
  have h := abs_dist_sub_le q (p+U (point x i)) p
  rwa [dist_comm q p,show dist (p+U (point x i)) p = ‖point x i‖ by
    rw [dist_eq_norm_sub,add_sub_cancel_left,U.norm_map]] at h

lemma Active.length {i : Index} (u : Active n A Q F p (scale i)) (s : Steep m n)
    (h : BoxMin m n A Q) (ha : Apart 0.99 F) (hp : p ∈ F) (hf : Framed n A Q F p U)
    (hi : i ∉ remainderSet) :
    1.90*scale i < dist p (locate F p (shape A Q) U i) := by
  have b := (located_length.trans (u.located s h ha hp hf).2).trans (u.tolerance_le (scale_one i))
  linarith only [abs_le.mp b,norm_distant hi,(norm_comparison h.1 i).1,scale_one i]

lemma located_injective (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (hp : p ∈ F) (hf : Framed n A Q F p U) {j : Index}
    (hi : Active n A Q F p (scale i)) (hj : Active n A Q F p (scale j))
    (eq : locate F p (shape A Q) U i = locate F p (shape A Q) U j) : i = j := by
  by_contra ne
  have b := small_apart (small_box h.1) (point_mem _ i) (point_mem _ j) ((point_inj _).ne ne)
  have u := (hi.located s h ha hp hf).2.trans (hi.tolerance_le (scale_one i))
  have v := (hj.located s h ha hp hf).2.trans (hj.tolerance_le (scale_one j))
  rw [eq] at u
  have d := dist_triangle_left _ _ _ |>.trans (add_le_add u v)
  rw [dist_add_left,U.isometry.dist_eq] at d
  linarith

lemma cover_actual (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (hp : p ∈ F) (hf : Framed n A Q F p U) (hq : q ∈ F) (hd : 1.90 < dist p q)
    (u : Active n A Q F p (dist p q/1.90)) :
    ∃ i, i ∉ remainderSet ∧ Active n A Q F p (scale i) ∧
      ‖point (shape A Q) i‖ ≤ dist p q+1 ∧ locate F p (shape A Q) U i = q := by
  have ht : 1 ≤ dist p q/1.90 := by rw [le_div_iff₀ (by norm_num)]; linarith
  obtain ⟨y,hy,d⟩ := (u.chart s h ha hp hf ht).2 _ hq (by rw [← mul_div_assoc,le_div_iff₀ (by norm_num)]; linarith)
  obtain ⟨i,rfl⟩ := (point_range _).symm.subset hy
  have b := d.trans (u.tolerance_le ht)
  have e := abs_le.mp (located_length.trans b)
  refine ⟨i,fun hi => by linarith [close_reference h.1 hi],u.mono
    (zero_le_one.trans (scale_one _)) ?_,by linarith,locate_eq ha hq b⟩
  exact max_le ht (by rw [le_div_iff₀ (by norm_num)]; linarith [(norm_comparison h.1 i).1])

lemma uncovered_tail (s : Steep m n) (ha : Apart 0.99 F) {D : Finset E} (hd : D ⊆ F)
    (hl : ∀ q ∈ D, 1.90 < dist p q)
    (hn : ∀ q ∈ D, ¬Active n A Q F p (dist p q/1.90)) :
    -4e-8*gain n*radiusCost n A Q F p ≤ ∑ q ∈ D, V m n (dist p q) := by
  by_cases h : D.Nonempty
  · obtain ⟨q,hq,d⟩ := exists_min_image D (dist p) h
    have b := hl q hq
    have t := le_of_not_gt (hn q hq)
    have e : (1.90/dist p q)^97 ≤ radiusCost n A Q F p := by
      have h₀ : 0 < dist p q := by linarith
      apply le_trans (pow_le_pow_of_le_one (by positivity)
        ((div_le_one h₀).mpr b.le) (by decide : 16 ≤ 97))
      rw [div_pow,div_le_iff₀ (by positivity)]
      rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)] at t
      simpa using t
    exact (mul_le_mul_of_nonpos_left e (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (gain_pos n).le)).trans (scaled_tail s (ha.mono hd) b.le d)
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (gain_pos n).le) (radius_nn _ _ _ _ _)

def CoversLabels (A Q : ℝ) (F : Finset E) (T : Finset Index) :=
  ∀ p ∈ F, ∀ q ∈ F, ∀ i, ‖point (shape A Q) i‖ ≤ dist p q+1 → i ∈ T

lemma eventually_covers (h : nearBox A Q) (F : Finset E) :
    ∀ᶠ T in atTop, CoversLabels A Q F T := by
  unfold CoversLabels
  apply (eventually_all_finset _).mpr
  intro p _
  apply (eventually_all_finset _).mpr
  intro q _
  have b := (finite_ball (small_apart (small_box h)) 0
    (by positivity : 0 ≤ dist p q+1)).preimage (point_inj (shape A Q)).injOn
  filter_upwards [eventually_ge_atTop b.toFinset] with T hT
  intro i hi
  exact hT (b.mem_toFinset.mpr ⟨point_mem _ _,by simpa⟩)

theorem remote_cover (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (hp : p ∈ F) (hd : Clear n F p 80) (hf : Framed n A Q F p U)
    {T : Finset Index} (ht : CoversLabels A Q F T) :
    (∑ i ∈ T \ remainderSet, if Active n A Q F p (scale i) then
        V m n (dist p (locate F p (shape A Q) U i)) else 0)
      - 4e-8*gain n*radiusCost n A Q F p ≤ remote m n F p := by
  let S := (T \ remainderSet).filter fun i => Active n A Q F p (scale i)
  let f := locate F p (shape A Q) U
  let D := F.filter fun q => 1.90 < dist p q
  have z (i) (hi : i ∈ S) : Active n A Q F p (scale i) := (mem_filter.mp hi).2
  have inj : Set.InjOn f S := fun _ hi _ hj => located_injective s h ha hp hf (z _ hi) (z _ hj)
  have sub : S.image f ⊆ D := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have l := (z i hi).length s h ha hp hf (mem_sdiff.mp (mem_filter.mp hi).1).2
    exact mem_filter.mpr ⟨((z i hi).located s h ha hp hf).1,by
      unfold f; linarith only [l,scale_one i]⟩
  have lo (q) (hq : q ∈ D \ S.image f) := mem_filter.mp (mem_sdiff.mp hq).1
  have e := uncovered_tail (A:=A) (Q:=Q) s ha (D:=D \ S.image f) (fun _ hq => (lo _ hq).1)
    (fun _ hq => (lo _ hq).2) (by
      intro q hq u
      obtain ⟨i,hi,b,v,rfl⟩ := cover_actual s h ha hp hf (lo q hq).1 (lo q hq).2 u
      exact (mem_sdiff.mp hq).2 (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht p hp _ (lo _ hq).1 i v,hi⟩,b⟩,rfl⟩))
  rw [remote,ite_eq_left (hd.1.restrict p (by norm_num)),← sum_filter,← sum_filter,
    ← sum_sdiff sub,sum_image inj]
  change (∑ i ∈ S, V m n (dist p (f i))) - _ ≤ _
  linarith only [e]
end Mie
