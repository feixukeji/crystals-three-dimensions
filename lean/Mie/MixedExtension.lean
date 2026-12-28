import Mie.MixedBase

/-! Interpolate first in each of the two horizontal integer coordinates
and then along the stack. The two central samples in each direction
are the indices 0 and -1 of the offset sublattice. -/
noncomputable section
open scoped Classical
open Ground (E Idx)
open Real
namespace Mie.Frames
open Hcp
set_option maxHeartbeats 1150000
variable {m n A Q t : ℝ} {F : Finset E} {i j k : ℤ} (f : Frames n A Q F)

private lemma extend_x (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t)
    (hj : j = 0 ∨ j = -1) (hk : k = 0 ∨ k = -1) (hd : inside t (mixed i j k)) :
    |f.moment t (mixed i j k)| ≤ 2500*t^2*unitError n A Q F t := by
  have e := error_nn n A Q F t
  have l : 0 ≤ 40*unitError n A Q F t := by positivity
  have b : 0 ≤ 60*unitError n A Q F t := by positivity
  apply le_trans (interpolate_line ht b l (fun x => f.moment t (mixed x j k))
    (fun x => inside t (mixed x j k)) ?_ (close_xy ht (.inl rfl) hj hk) (close_xy ht (.inr rfl) hj hk)
    (f.mixed_base s h ha ht (.inl rfl) hj hk) (f.mixed_base s h ha ht (.inr rfl) hj hk) ?_ i hd
    (quad_indices ht hd).1)
  · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 1 ≤ 2)) e,
      mul_nonneg (sq_nonneg t) e]
  · intro u v w hu hw a b
    simp only [inside_iff ht,quad] at a b ⊢
    have d := line_convex (a:=1) (b:=(j:ℝ)+1)
      (c:=16*t^2-j^2-j-1/3-2/3*(2*(k:ℝ)+1)^2) (by norm_num) hu hw
      (by linarith) (by linarith)
    linarith
  · intro x hx hp hm
    simpa [mixed] using f.across_line s h ha ht (d:=(1,0,0)) (y:=(x,j,k)) (.inl rfl) hx
      (by simpa using hp) (by simpa using hm)

private lemma extend_y (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t)
    (hk : k = 0 ∨ k = -1) (hd : inside t (mixed i j k)) (h₀ : inside t (mixed i 0 k))
    (h₁ : inside t (mixed i (-1) k)) :
    |f.moment t (mixed i j k)| ≤ 35000*t^4*unitError n A Q F t := by
  have e := error_nn n A Q F t
  have l : 0 ≤ 40*unitError n A Q F t := by positivity
  have b : 0 ≤ 2500*t^2*unitError n A Q F t := by positivity
  apply le_trans (interpolate_line ht b l (fun y => f.moment t (mixed i y k))
    (fun y => inside t (mixed i y k)) ?_ h₀ h₁
    (f.extend_x s h ha ht (.inl rfl) hk h₀) (f.extend_x s h ha ht (.inr rfl) hk h₁) ?_ j hd
    (quad_indices ht hd).2.1)
  · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 3 ≤ 4)) e,
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 2 ≤ 4)) e,
      mul_nonneg (show 0 ≤ t^4 by positivity) e]
  · intro u v w hu hw a b
    simp only [inside_iff ht,quad] at a b ⊢
    have d := line_convex (a:=1) (b:=(i:ℝ)+1)
      (c:=16*t^2-i^2-i-1/3-2/3*(2*(k:ℝ)+1)^2) (by norm_num) hu hw
      (by linarith) (by linarith)
    linarith
  · intro y hy hp hm
    simpa [mixed] using f.across_line s h ha ht (d:=(0,1,0)) (y:=(i,y,k)) (.inr (.inl rfl)) hy
      (by simpa using hp) (by simpa using hm)

theorem mixed_bound (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t)
    {y : Idx} (hy : ‖point 0 (other y)‖ ≤ 3*t) :
    |f.moment t (other y)| ≤ 460000*t^6*unitError n A Q F t := by
  obtain ⟨i,j,k⟩ := y
  have hd : inside t (mixed i j k) := hy.trans (by linarith)
  have e := error_nn n A Q F t
  have l : 0 ≤ 40*unitError n A Q F t := by positivity
  have b : 0 ≤ 35000*t^4*unitError n A Q F t := by positivity
  obtain ⟨a₀,b₀,c₀⟩ := mixed_projection ht hy (l:=0) (.inl rfl)
  obtain ⟨a₁,b₁,c₁⟩ := mixed_projection ht hy (l:= -1) (.inr rfl)
  apply le_trans (interpolate_line ht b l (fun z => f.moment t (mixed i j z))
    (fun z => inside t (mixed i j z)) ?_ a₀ a₁
    (f.extend_y s h ha ht (.inl rfl) a₀ b₀ c₀) (f.extend_y s h ha ht (.inr rfl) a₁ b₁ c₁)
    ?_ k hd (quad_indices ht hd).2.2)
  · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 5 ≤ 6)) e,
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 2 ≤ 6)) e,
      mul_nonneg (show 0 ≤ t^6 by positivity) e]
  · intro u v w hu hw a b
    simp only [inside_iff ht,quad] at a b ⊢
    have d := line_convex (a:=8/3) (b:=8/3)
      (c:=16*t^2-i^2-(i:ℝ)*j-j^2-i-j-1) (by norm_num) hu hw
      (by linarith) (by linarith)
    linarith
  · intro z hz hp hm
    simpa [mixed] using f.across_line s h ha ht (d:=(0,0,1)) (y:=(i,j,z))
      (.inr (.inr (.inr rfl))) hz (by simpa using hp) (by simpa using hm)

theorem moment_bound (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (u : Index) :
    |f.moment (scale u) u| ≤ 500000*(scale u)^6*unitError n A Q F (scale u) := by
  suffices w : ∀ t : ℝ, 1 ≤ t → ‖point 0 u‖ ≤ 2*t →
      |f.moment t u| ≤ 500000*t^6*unitError n A Q F t from w _ (scale_one u) (scale_upper u)
  intro t ht hu
  have e := error_nn n A Q F t
  have v := mul_le_mul_of_nonneg_right (one_le_pow₀ ht (n:=6)) e
  obtain ⟨b,x⟩ := u
  cases b
  · have l : inside t (same x) := hu.trans (by linarith)
    have g (y : Idx) (hy : ‖point 0 (same y)‖ ≤ 2*t) : ‖point 0 (other y)‖ ≤ 3*t := by
      have e := pos_plus 0 y 0
      rw [zero_add] at e
      have a : ‖point 0 (other 0)‖ = 1 := by
        change ‖point 0 (firstLabel 6)‖ = 1; rw [first_point,Mie.Star.step_unit]
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    have b := g x hu
    have z₀ : inverse (same x) = same (-x) := by simp [inverse,relative,same,origin]
    have a := g (-x) (by rw [← z₀,inverse_length]; exact hu)
    have r := f.mixed_bound s h ha ht b
    have z := f.mixed_bound s h ha ht a
    have d := f.differences s h ha ht l (b:=0) (first_inside ht 6)
      (by rw [zero_add]; exact b.trans (by linarith))
      (by rw [zero_sub]; exact a.trans (by linarith))
    have t₀ : f.moment t (other 0) = 0 := f.first_zero ha ht 6
    rw [zero_add,zero_sub,t₀] at d
    change |f.moment t (same x)| ≤ _
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp d,abs_le.mp z,abs_le.mp r,
      abs_le.mp (f.same_symm s h ha ht l),v,e]
  · exact (f.mixed_bound s h ha ht (y:=x) (hu.trans (by linarith))).trans (by linarith only [v,e])

end Mie.Frames
