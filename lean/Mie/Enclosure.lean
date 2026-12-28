import Mie.LowEnergy
import Mie.Relax

noncomputable section
open scoped Classical
open Ground Finset Real
namespace Mie.Hcp

variable {m n : ℝ} {x : Shape}

lemma lower_scales (ha : Apart 0.99 (P x)) : 0.98 ≤ a x ^ 2 ∧ 0.36 ≤ b x ^ 2 := by
  have h (i : Index) (hi : i ≠ origin) : 0.99 ≤ ‖point x i‖ := by
    have he := ha (point_mem x i) (point_mem x origin) ((point_inj x).ne hi)
    simpa only [point_zero,dist_zero_right] using he
  have hu := h (false,1,0,0) (by decide)
  have hw := h (false,0,0,1) (by decide)
  have u := norm_sq x (false,1,0,0)
  have w := norm_sq x (false,0,0,1)
  norm_num [hor,ver,parity] at u w
  constructor <;> nlinarith

lemma square_near (s : Steep m n) {r : ℝ} (hr : |r-1| ≤ δ n) :
    0.9999 ≤ r^2 ∧ r^2 ≤ 1.0001 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (hr.trans (delta_bounds s).2)
  constructor <;> nlinarith

lemma closest_shell (s : Steep m n) (ha : Apart 0.99 (P x)) (i : Index)
    (hd : |‖point x i‖-1| ≤ δ n) :
    i ∈ inner ∧ (inShell 9 0 i ∨ inShell 3 6 i ∨ inShell 0 24 i) := by
  obtain ⟨hl,hu⟩ := square_near s hd
  obtain ⟨ha,hb⟩ := lower_scales ha
  have hn := norm_sq x i
  have hi : i ∈ inner := by
    by_contra he
    have hr : (27:ℝ) ≤ hor i + (ver i:ℝ) := by exact_mod_cast outside i he
    have hu' : (0:ℝ) ≤ hor i := by exact_mod_cast hor_nn i
    have hv' : (0:ℝ) ≤ ver i := by exact_mod_cast ver_nn i
    linarith only [hu,hn,hr,hu',mul_le_mul_of_nonneg_right ha hu',mul_le_mul_of_nonneg_right hb hv']
  refine ⟨hi,?_⟩
  rcases counts.1 i hi with h|h|h|h|h
  · rw [h.1,h.2] at hn; push_cast at hn; linarith
  · exact .inl h
  · exact .inr (.inl h)
  · rw [h.1,h.2] at hn; push_cast at hn; linarith
  · exact .inr (.inr h)

lemma near_of_twelve (s : Steep m n) (ha : Apart 0.99 (P x)) (ht : TwelveNear n (P x)) :
    nearBox (a x ^ 2) ((a x ^ 2+2*b x ^ 2)/3) := by
  obtain ⟨T,hm,hc,hd⟩ := ht
  let J (r v : ℤ) := inner.filter (inShell r v)
  let Z := J 0 24
  obtain ⟨_,hu,hq,_,hz,_⟩ := counts
  have force (r v : ℤ) (hk : (J r v).card = 6) :
      ∃ i, |‖point x i‖-1| ≤ δ n ∧ ¬ inShell r v i ∧ ¬ inShell 0 24 i := by
    by_contra! hn
    have hsub : T ⊆ (J r v ∪ Z).image (point x) := by
      intro p hp
      obtain ⟨i,hp'⟩ := (point_range x).symm.subset (hm hp)
      have hi := hd p hp
      rw [← hp'] at hi
      have hi' := (closest_shell s ha i hi).1
      refine mem_image.mpr ⟨i,mem_union.mpr ?_,hp'⟩
      by_cases h : inShell r v i
      · exact .inl (mem_filter.mpr ⟨hi',h⟩)
      · exact .inr (mem_filter.mpr ⟨hi',hn i hi h⟩)
    have hle := (card_le_card hsub).trans (card_image_le.trans (card_union_le (J r v) Z))
    have hz' : Z.card = 2 := hz
    omega
  obtain ⟨i,hi,h₁,h₂⟩ := force 3 6 hq
  obtain ⟨j,hj,h₃,h₄⟩ := force 9 0 hu
  have ei := (closest_shell s ha i hi).2.resolve_right (not_or.mpr ⟨h₁,h₂⟩)
  have ej := ((closest_shell s ha j hj).2.resolve_left h₃).resolve_right h₄
  have n₁ := norm_sq x i
  have n₂ := norm_sq x j
  rw [ei.1,ei.2] at n₁
  rw [ej.1,ej.2] at n₂
  push_cast at n₁ n₂
  obtain ⟨li,ui⟩ := square_near s hi
  obtain ⟨lj,uj⟩ := square_near s hj
  unfold nearBox
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma recover (x : Shape) : shape (a x ^ 2) ((a x ^ 2+2*b x ^ 2)/3) = x := by
  rw [shape,show (3*((a x ^ 2 + 2*b x ^ 2)/3) - a x ^ 2)/2 = b x ^ 2 by ring,
    sqrt_sq (a_pos x).le,sqrt_sq (b_pos x).le,a,b,log_exp,log_exp]

lemma low_enclosed (H : L12) (s : Steep m n) (he : e m n x ≤ -6) :
    ∃ A Q, nearBox A Q ∧ shape A Q = x := by
  obtain ⟨ha,ht⟩ := crystal_low H s he
  exact ⟨_,_,near_of_twelve s ha ht,recover x⟩

theorem global_min (H : L12) (s : Steep m n) :
    ∃ x, ∀ y, e m n x ≤ e m n y := by
  obtain ⟨A,Q,h⟩ := box_minimum s
  refine ⟨shape A Q,fun y => ?_⟩
  by_cases hy : e m n y ≤ -6
  · obtain ⟨a,q,ha,rfl⟩ := low_enclosed H s hy
    exact h.2 a q ha
  have he := h.2 _ _ ideal_box
  rw [shape_unit] at he
  linarith [ideal_upper s]

theorem axis (H : L12) (s : Steep m n) (h : ∀ y, e m n x ≤ e m n y) : b x < a x := by
  obtain ⟨A,Q,hb,rfl⟩ := low_enclosed H s ((h 0).trans (ideal_upper s).le)
  exact BoxMin.axial ⟨hb,fun _ _ _ => h _⟩ s
end Mie.Hcp
