import Mie.Differences

/-! The midpoint of the two vertical sites is the centroid of their
three common neighbours. The other nine pairs are all first bonds. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Ground (E Idx)
open Ground.Star Finset Real
namespace Mie
open Hcp
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def axialLabel : Index := same (0,0,1)
abbrev upper₀ : Index := firstLabel 6
abbrev upper₁ : Index := firstLabel 7
abbrev upper₂ : Index := firstLabel 8

lemma axial_inside {t : ℝ} (ht : 1 ≤ t) : inside t axialLabel := by
  have h := ideal_sq axialLabel
  norm_num [axialLabel,same,hor,ver,parity] at h
  unfold inside axialLabel same; nlinarith

lemma first_inside {t : ℝ} (ht : 1 ≤ t) (i : I) : inside t (firstLabel i) := by
  rw [inside,first_point,Mie.Star.step_unit]; linarith

lemma pyramid_eq (o z a b c : E) :
    9*dist o z^2 + 4*(dist a b^2+dist b c^2+dist c a^2) -
    6*(dist o a^2+dist o b^2+dist o c^2+dist z a^2+dist z b^2+dist z c^2) =
    -‖(3:ℝ) • (o+z)-(2:ℝ) • (a+b+c)‖^2 := by
  simp only [dist_eq_norm_sub,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

lemma pyramid_pos (x : Shape) : (3:ℝ) • (point x origin+point x axialLabel) =
    (2:ℝ) • (point x upper₀+point x upper₁+point x upper₂) := by
  rw [point_zero,first_point,first_point,first_point]
  simp [point,node,Mie.Star.step,d,axialLabel,same]; module

lemma pyramid_lensq (A Q : ℝ) :
    9*lensq A Q (relative origin axialLabel) +
    4*(lensq A Q (relative upper₀ upper₁)+lensq A Q (relative upper₁ upper₂)+
      lensq A Q (relative upper₂ upper₀)) -
    6*(lensq A Q (relative origin upper₀)+lensq A Q (relative origin upper₁)+
      lensq A Q (relative origin upper₂)+lensq A Q (relative axialLabel upper₀)+
      lensq A Q (relative axialLabel upper₁)+lensq A Q (relative axialLabel upper₂)) = 0 := by
  norm_num [lensq,hor,ver,parity,relative,origin,axialLabel,upper₀,upper₁,upper₂,firstLabel,same]
  ring

variable {m n A Q t : ℝ} {F : Finset E}
namespace Frames
variable (f : Frames n A Q F)

lemma pyramid_err (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t)
    {a : Flag} (hd : a ∈ flags n A Q F t) :
    ‖(3:ℝ) • (f.place a origin+f.place a axialLabel) -
      (2:ℝ) • (f.place a upper₀+f.place a upper₁+f.place a upper₂)‖ ≤ 12*accuracy n A Q F a.2 t := by
  have e : (3:ℝ) • (f.place a origin+f.place a axialLabel) -
      (2:ℝ) • (f.place a upper₀+f.place a upper₁+f.place a upper₂) =
      (3:ℝ) • (f.err a origin+f.err a axialLabel) -
      (2:ℝ) • (f.err a upper₀+f.err a upper₁+f.err a upper₂) := by
    have g := congrArg (f.axes a.1 a.2) (pyramid_pos (shape A Q))
    simp only [map_smul,map_add] at g
    unfold err
    linear_combination (norm := module) g
  have w {i : Index} (hi : inside t i) := f.err_bound s h ha ht hd hi
  have k := add_le_add (w (show inside t origin by rw [inside,point_zero,norm_zero]; linarith))
    (w (axial_inside ht))
  have u := (norm_add_le _ _).trans (add_le_add (w (first_inside ht 6)) (w (first_inside ht 7)))
  have v := (norm_add_le _ _).trans (add_le_add u (w (first_inside ht 8)))
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  unfold upper₀ upper₁ upper₂
  linarith only [v,(norm_add_le _ _).trans k]

lemma pyramid_average (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t) :
    let G := f.averaged t
    |9*G origin axialLabel+4*(G upper₀ upper₁+G upper₁ upper₂+G upper₂ upper₀)-
      6*(G origin upper₀+G origin upper₁+G origin upper₂+G axialLabel upper₀+
        G axialLabel upper₁+G axialLabel upper₂)| ≤ unitError n A Q F t := by
  simp only [averaged,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  apply small_sum ha ht (Subset.refl _)
  intro a hd
  have v := pyramid_eq (f.place a origin) (f.place a axialLabel)
    (f.place a upper₀) (f.place a upper₁) (f.place a upper₂)
  have w := (pow_le_pow_left₀ (norm_nonneg _) (f.pyramid_err s h ha ht hd) 2).trans (accuracy_sq ht)
  have u := pyramid_lensq (A+strainA A F a.2) (Q+strainQ Q F a.2)
  have b := mul_nonneg (allowance_nn n A Q F t a.2) (show 0 ≤ t^6 by positivity)
  rw [abs_le]
  constructor <;> nlinarith only [v,w,u,b]

theorem vertical (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t) :
    |f.moment t axialLabel| ≤ 12*unitError n A Q F t := by
  have b {i j} (hi : inside t i) (hj : inside t j) (k : I) (e : relative i j = firstLabel k) :
      |f.averaged t i j| ≤ 2*unitError n A Q F t := by
    have l := f.pair_moment s h ha ht hi hj (by rw [e]; exact first_inside ht k)
    rwa [e,f.first_zero ha ht,sub_zero] at l
  have u := first_inside ht 6
  have v := first_inside ht 7
  have w := first_inside ht 8
  have o : inside t origin := by rw [inside,point_zero,norm_zero]; linarith
  have z := axial_inside ht
  have l := f.pyramid_average s h ha ht
  dsimp only at l
  unfold moment
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp l,abs_le.mp (b u v 0 (by decide)),
    abs_le.mp (b v w 2 (by decide)),abs_le.mp (b w u 4 (by decide)),
    abs_le.mp (b o u 6 (by decide)),abs_le.mp (b o v 7 (by decide)),
    abs_le.mp (b o w 8 (by decide)),abs_le.mp (b z u 9 (by decide)),
    abs_le.mp (b z v 10 (by decide)),abs_le.mp (b z w 11 (by decide)),error_nn n A Q F t]
end Frames
end Mie
