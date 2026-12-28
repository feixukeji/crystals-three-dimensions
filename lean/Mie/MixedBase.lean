import Mie.Pyramid
import Mie.Interpolate

noncomputable section
open scoped Classical
open Ground (E Idx)
open Ground.Star Finset Real
namespace Mie
open Hcp
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev mixed (i j k : ℤ) : Index := other (i,j,k)

def quad (i j k : ℤ) :=
  (i:ℝ)^2 + i*j + (j:ℝ)^2 + i + j + 1/3 + 2/3*(2*(k:ℝ)+1)^2

lemma mixed_sq (i j k : ℤ) : ‖point 0 (mixed i j k)‖^2 = quad i j k := by
  simp [point,offset_sq,a,b,quad]

variable {m n A Q t : ℝ} {F : Finset E} {i j k : ℤ}

lemma inside_iff (ht : 1 ≤ t) : inside t (mixed i j k) ↔ quad i j k ≤ 16*t^2 := by
  rw [inside,← sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 4*t),mixed_sq,
    show (4*t)^2 = 16*t^2 by ring]

lemma quad_bounds (i j k : ℤ) :
    0.6*(i:ℝ)^2 ≤ quad i j k ∧ 0.6*((i:ℝ)^2+i) ≤ quad i j k ∧
    0.6*(j:ℝ)^2 ≤ quad i j k ∧ 0.6*(k:ℝ)^2 ≤ quad i j k := by
  have e : (2*(k:ℝ)+1)^2 ≥ 1 := by
    rcases le_or_gt 0 k with h|h
    · nlinarith [(by exact_mod_cast h : (0:ℝ) ≤ k)]
    · nlinarith [(by exact_mod_cast (by omega : k ≤ -1) : (k:ℝ) ≤ -1)]
  unfold quad
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [e,sq_nonneg (2*(j:ℝ)+i+1),sq_nonneg (3*(i:ℝ)+5)]
  · linarith only [e,sq_nonneg (2*(j:ℝ)+i+1),sq_nonneg (3*(i:ℝ)-1)]
  · linarith only [e,sq_nonneg (2*(i:ℝ)+j+1),sq_nonneg (3*(j:ℝ)+5)]
  · linarith only [e,sq_nonneg ((k:ℝ)+1),sq_nonneg (2*(i:ℝ)+j+1),sq_nonneg (3*(j:ℝ)+1)]

lemma quad_indices (ht : 1 ≤ t) (h : inside t (mixed i j k)) :
    |(i:ℝ)| ≤ 6*t ∧ |(j:ℝ)| ≤ 6*t ∧ |(k:ℝ)| ≤ 6*t := by
  obtain ⟨l,_,u,r⟩ := quad_bounds i j k
  have v := (inside_iff ht).mp h
  refine ⟨?_,?_,?_⟩ <;> apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp <;>
    rw [sq_abs] <;> linarith only [l,u,r,v,sq_nonneg t]

lemma close_xy (ht : 1 ≤ t) (hi : i = 0 ∨ i = -1) (hj : j = 0 ∨ j = -1)
    (hk : k = 0 ∨ k = -1) : inside t (mixed i j k) := by
  rw [inside_iff ht]
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
    norm_num [quad] <;> nlinarith

lemma mixed_projection (ht : 1 ≤ t) (h : ‖point 0 (mixed i j k)‖ ≤ 3*t) {l : ℤ}
    (hl : l = 0 ∨ l = -1) :
    inside t (mixed i j l) ∧ inside t (mixed i 0 l) ∧ inside t (mixed i (-1) l) := by
  have e := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mixed_sq] at e
  have w : quad i j l ≤ quad i j k := by
    have b : 1 ≤ (2*(k:ℝ)+1)^2 := by
      rcases le_or_gt 0 k with e|e
      · nlinarith [(by exact_mod_cast e : (0:ℝ) ≤ k)]
      · nlinarith [(by exact_mod_cast (by omega : k ≤ -1) : (k:ℝ) ≤ -1)]
    rcases hl with rfl|rfl <;> unfold quad <;> push_cast <;> linarith
  obtain ⟨a,b,_⟩ := quad_bounds i j k
  simp only [inside_iff ht]
  refine ⟨by linarith [sq_nonneg t],?_,?_⟩ <;>
    rcases hl with rfl|rfl <;> unfold quad <;> push_cast <;> linarith [one_le_pow₀ ht (n:=2)]

namespace Frames
variable (f : Frames n A Q F)

lemma across_line (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t)
    {d y : Idx} (hd : same d = firstLabel 0 ∨ same d = firstLabel 1 ∨ same d = firstLabel 5 ∨
      same d = axialLabel)
    (hy : inside t (other y)) (hp : inside t (other (y+d))) (hm : inside t (other (y-d))) :
    |f.moment t (other (y+d))+f.moment t (other (y-d))-2*f.moment t (other y)| ≤
      40*unitError n A Q F t := by
  have u := error_nn n A Q F t
  have d₀ : inside t (same d) ∧ |f.moment t (same d)| ≤ 12*unitError n A Q F t := by
    rcases hd with e|e|e|e <;> rw [e]
    · exact ⟨first_inside ht 0,by rw [f.first_zero ha ht,abs_zero]; linarith⟩
    · exact ⟨first_inside ht 1,by rw [f.first_zero ha ht,abs_zero]; linarith⟩
    · exact ⟨first_inside ht 5,by rw [f.first_zero ha ht,abs_zero]; linarith⟩
    · exact ⟨axial_inside ht,f.vertical s h ha ht⟩
  have a := f.differences s h ha ht d₀.1 hy hp hm
  have b := f.same_symm s h ha ht d₀.1
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b,abs_le.mp d₀.2,u]

lemma mixed_corner (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t)
    (hk : k = 0 ∨ k = -1) :
    |f.moment t (mixed (-1) (-1) k)| ≤ 60*unitError n A Q F t := by
  have l (x y : ℤ) (e : x = 0 ∧ y = 0 ∨ x = -1 ∧ y = 0 ∨ x = 0 ∧ y = -1 ∨
      x = -1 ∧ y = -1 ∨ x = -1 ∧ y = 1 ∨ x = 1 ∧ y = -1) : inside t (mixed x y k) := by
    rw [inside_iff ht]
    rcases hk with rfl|rfl <;> rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [quad] <;> nlinarith
  have a := f.across_line s h ha ht (d:=(1,0,0)) (.inl rfl)
    (y:=(0,-1,k)) (l _ _ (by decide)) (by simpa using l 1 (-1) (by decide))
    (by simpa using l (-1) (-1) (by decide))
  have b := f.across_line s h ha ht (d:=(0,1,0)) (.inr (.inl rfl))
    (y:=(-1,0,k)) (l _ _ (by decide)) (by simpa using l (-1) 1 (by decide))
    (by simpa using l (-1) (-1) (by decide))
  have c := f.across_line s h ha ht (d:=(1,-1,0)) (.inr (.inr (.inl rfl)))
    (y:=(0,0,k)) (l _ _ (by decide)) (by simpa using l 1 (-1) (by decide))
    (by simpa using l (-1) 1 (by decide))
  have e : f.moment t (mixed 0 0 k) = 0 ∧ f.moment t (mixed (-1) 0 k) = 0 ∧
      f.moment t (mixed 0 (-1) k) = 0 := by
    rcases hk with rfl|rfl
    · exact ⟨f.first_zero ha ht 6,f.first_zero ha ht 7,f.first_zero ha ht 8⟩
    · exact ⟨f.first_zero ha ht 9,f.first_zero ha ht 10,f.first_zero ha ht 11⟩
  unfold mixed at e ⊢
  norm_num at a b c
  rw [abs_le]
  constructor <;> linarith only [e,abs_le.mp a,abs_le.mp b,abs_le.mp c]

lemma mixed_base (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t)
    (hi : i = 0 ∨ i = -1) (hj : j = 0 ∨ j = -1) (hk : k = 0 ∨ k = -1) :
    |f.moment t (mixed i j k)| ≤ 60*unitError n A Q F t := by
  have b (l : I) : |f.moment t (firstLabel l)| ≤ 60*unitError n A Q F t := by
    rw [f.first_zero ha ht,abs_zero]
    exact mul_nonneg (by norm_num) (error_nn _ _ _ _ _)
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · rcases hk with rfl|rfl
    · exact b 6
    · exact b 9
  · rcases hk with rfl|rfl
    · exact b 8
    · exact b 11
  · rcases hk with rfl|rfl
    · exact b 7
    · exact b 10
  · exact f.mixed_corner s h ha ht hk
end Frames
end Mie
