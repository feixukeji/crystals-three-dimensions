import Mie.FirstAverage

/-! A translated parallelogram gives second differences in each
lattice direction. We use both orientations of its translation edge. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Ground (E Idx)
open Finset Real
namespace Mie
open Hcp
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Hcp
abbrev same (a : Idx) : Index := (false,a)
abbrev other (a : Idx) : Index := (true,a)

def inside (t : ℝ) (i : Index) := ‖point 0 i‖ ≤ 4*t

lemma pos_plus (x : Shape) (a b : Idx) :
    point x (other (b+a)) = point x (same a)+point x (other b) := by
  simp [point,node,add_smul]; abel

lemma relative_cross (a b : Idx) : relative (same a) (other b) = other (b-a) := rfl
lemma relative_same (a b : Idx) : relative (other b) (other (b+a)) = same (-a) := by
  simp [relative,same]

lemma lensq_diff (A Q : ℝ) (a b : Idx) :
    lensq A Q (other (b+a)) + lensq A Q (other (b-a)) -
      lensq A Q (same a) - lensq A Q (other b) -
      lensq A Q (same (-a)) - lensq A Q (other b) = 0 := by
  simp [lensq,hor,ver,parity]; ring

lemma same_neg {t : ℝ} {a : Idx} (ha : inside t (same a)) : inside t (same (-a)) := by
  have e : inverse (same a) = same (-a) := by simp [inverse,same,relative,origin]
  unfold inside; rw [← e,inverse_length]; exact ha

end Hcp

lemma parallelogram_sq (o x y z : E) :
    dist o z^2 + dist x y^2 - dist o x^2 - dist o y^2 - dist y z^2 - dist x z^2 =
     -‖o+z-(x+y)‖^2 := by
  simp only [dist_eq_norm_sub,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right]
  ring

variable {m n A Q t : ℝ} {F : Finset E} {a b : Idx}

lemma accuracy_sq {p : E} (ht : 1 ≤ t) :
    (12*accuracy n A Q F p t)^2 ≤ allowanceAt n A Q F t p*t^6 := by
  have b := mass_mono (n:=n) (A:=A) (Q:=Q) (F:=F)
    (show dist p p + 120*t ≤ 130*t by rw [dist_self]; linarith)
  have h := pow_nonneg (by linarith : 0 ≤ t) 4
  have u := pow_nonneg (by linarith : 0 ≤ t) 6
  rw [accuracy,mul_pow,mul_pow,mul_pow,sq_sqrt (mass_nn _ _ _ _ _ _),allowanceAt]
  linarith only [mul_le_mul_of_nonneg_right b h,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 4 ≤ 6)) (mass_nn n A Q F p (130*t)),
    mul_nonneg h (mass_nn n A Q F p (130*t)),mul_nonneg (exception_nn n F p (130*t)) u]

namespace Frames
variable (f : Frames n A Q F)

def err (d : Flag) (i : Index) := f.place d i - (d.2 + f.axes d.1 d.2 (point (shape A Q) i))

lemma err_bound (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t)
    {d : Flag} (hd : d ∈ flags n A Q F t) {i : Index} (hi : inside t i) :
    ‖f.err d i‖ ≤ accuracy n A Q F d.2 t := by
  rw [err,← dist_eq_norm_sub]
  obtain ⟨hp,h₁⟩ := flag_mem.mp hd
  exact (f.match_point s h ha hp ht h₁ d.1 (by unfold inside at hi; linarith)).2

lemma parallelogram (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t)
    (a₀ : inside t (same a)) (b₀ : inside t (other b)) (c₀ : inside t (other (b+a))) :
    |f.moment t (other (b+a)) + f.averaged t (same a) (other b) -
      f.moment t (same a) - f.moment t (other b) -
      f.averaged t (other b) (other (b+a)) - f.averaged t (same a) (other (b+a))| ≤
      unitError n A Q F t := by
  unfold moment averaged
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply small_sum ha ht (Subset.refl _)
  intro d hd
  simp only [origin_rel,relative_cross,relative_same,add_sub_cancel_right]
  let z := f.place d origin + f.place d (other (b+a)) - (f.place d (same a)+f.place d (other b))
  have l : ‖z‖ ≤ 12*accuracy n A Q F d.2 t := by
    have e : z = f.err d (other (b+a)) - (f.err d (same a)+f.err d (other b)) := by
      have eq : f.place d origin = d.2 := f.loc_self (flag_mem.mp hd).1 ha _
      unfold z err
      rw [eq,pos_plus,map_add]; abel
    rw [e]
    have u := f.err_bound s h ha ht hd c₀
    have v := add_le_add (f.err_bound s h ha ht hd a₀) (f.err_bound s h ha ht hd b₀)
    exact (norm_sub_le _ _).trans ((add_le_add u ((norm_add_le _ _).trans v)).trans
      (by linarith only [norm_nonneg (f.err d (other (b+a))),u]))
  have u := parallelogram_sq (f.place d origin) (f.place d (same a)) (f.place d (other b))
    (f.place d (other (b+a)))
  have v := lensq_diff (A+strainA A F d.2) (Q+strainQ Q F d.2) a b
  have w := (pow_le_pow_left₀ (norm_nonneg z) l 2).trans (accuracy_sq ht)
  have h₁ := sq_nonneg ‖z‖
  unfold z at *
  rw [abs_le]
  constructor <;> linarith only [u,v,w,h₁]

theorem differences (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t)
    (a₀ : inside t (same a)) (b₀ : inside t (other b))
    (c₀ : inside t (other (b+a))) (d₀ : inside t (other (b-a))) :
    |f.moment t (other (b+a)) + f.moment t (other (b-a)) - 2*f.moment t (other b) -
      f.moment t (same a) - f.moment t (same (-a))| ≤ 7*unitError n A Q F t := by
  have u := f.parallelogram s h ha ht a₀ b₀ c₀
  have e := f.pair_moment s h ha ht a₀ b₀ d₀
  have v := f.pair_moment s h ha ht b₀ c₀ (by rw [relative_same]; exact same_neg a₀)
  have w := f.pair_moment s h ha ht a₀ c₀ (by rw [relative_cross,add_sub_cancel_right]; exact b₀)
  rw [relative_same] at v
  rw [relative_cross] at e
  rw [relative_cross,add_sub_cancel_right] at w
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp u,abs_le.mp e,abs_le.mp v,abs_le.mp w]

lemma same_symm (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t)
    (a₀ : inside t (same a)) :
    |f.moment t (same a)-f.moment t (same (-a))| ≤ 2*unitError n A Q F t := by
  have e : relative (same a) origin = same (-a) := by simp [relative,origin,same]
  have u := f.pair_moment s h ha ht a₀ (j:=origin) (by rw [point_zero,norm_zero]; linarith)
    (by rw [e]; exact same_neg a₀)
  have t₀ : f.averaged t (same a) origin = f.moment t (same a) := by
    unfold moment averaged
    apply sum_congr rfl
    intro d _
    rw [origin_rel,e,dist_comm]
    simp [lensq,same,hor,ver,parity]
  rwa [e,t₀] at u

end Frames
end Mie
