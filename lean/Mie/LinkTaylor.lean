import Mie.LinkStress

noncomputable section
open scoped Classical
open Ground (E Rotation)
open Ground.Star Finset Real
namespace Mie.Star
open Hcp
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {m n A Q B r : ℝ} {p : E} {F : Finset E}

def layer (g : ℝ → ℝ) (A Q : ℝ) := sideWeight (g (third A Q)) (g (3*A)) (g (2*A+Q))

lemma layer_sum (m n A Q : ℝ) : ∑ i, ∑ j, layer (W m n) A Q i j = thirdRef m n A Q := by
  have count : (univ.filter fun z : I × I => D true z.1 z.2 = 27 ∧ z.1 < 6 ∧ z.2 < 6).card = 12 :=
    by decide +kernel
  have t (a b c : ℝ) (z : I × I) : sideWeight a b c z.1 z.2 =
      (if D true z.1 z.2 = 24 then a/3 else 0) + (if D true z.1 z.2 = 27 then c/2 else 0) +
      (if D true z.1 z.2 = 27 ∧ z.1 < 6 ∧ z.2 < 6 then (b-c)/2 else 0) := by
    unfold sideWeight; split_ifs <;> first | ring1 | omega | tauto
  have v (a b c : ℝ) : ∑ z : I × I, sideWeight a b c z.1 z.2 = 2*a+6*b+12*c := by
    obtain ⟨_,_,l,u,_⟩ := shell_counts true
    unfold orderedShell at l u
    simp only [t,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,l,u,count,ite_true]
    push_cast; ring
  simp only [Fintype.sum_prod_type] at v
  exact v _ _ _

lemma higher_sq (h : nearBox A Q) (i j : I) (e : D true i j = 24 ∨ D true i j = 27) :
    dist (step (shape A Q) i) (step (shape A Q) j)^2 =
    if D true i j = 24 then third A Q else if i < 6 ∧ j < 6 then 3*A else 2*A+Q := by
  have tab : ∀ i j, D true i j = 24 ∨ D true i j = 27 →
      (heightCode i - heightCode j)^2 =
        if D true i j = 24 then 4 else if i < 6 ∧ j < 6 then 0 else 1 := by decide +kernel
  obtain ⟨U,hU⟩ := canonical
  have t := std_sq true i j
  rw [← U.isometry.dist_eq,hU,hU,dist_eq_norm_sub] at t
  rw [dist_eq_norm_sub,← stretch_step (shape A Q) i,← stretch_step (shape A Q) j,← map_sub,scaled_sq,t,PiLp.sub_apply,
    step_height,step_height,← sub_mul,mul_pow,← Int.cast_sub,← Int.cast_pow,tab i j e,
    Mie.h,Real.sq_sqrt (by norm_num),(shape_sq h).1,(shape_sq h).2]
  rcases e with e|e
  · norm_num [e,third]; ring
  · norm_num [e]; split <;> norm_num <;> ring

lemma higher_tangent (s : Steep m n) {x y : ℝ} (hx : 1.999 ≤ x^2) (hy : 1.6 ≤ y)
    (hu : y ≤ 1.90) (hx' : 0 ≤ x) (hx'' : x ≤ 2) (hB : 0 ≤ B)
    (hd : |y-x| ≤ 24000*√B) :
    W m n (x^2)+slopeV m n (x^2)*(y^2-x^2)-1e-12*B ≤ V m n y := by
  have e : |y^2-x^2| ≤ 1e5*√B := by
    rw [show y^2-x^2 = (y-x)*(y+x) by ring,abs_mul]
    have t : |y+x| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith only [mul_le_mul hd t (abs_nonneg _) (by positivity),sqrt_nonneg B]
  have b := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,mul_pow,sq_sqrt hB] at b
  have t := tangent_lower s (by norm_num) hx (by nlinarith : 1.999 ≤ y^2)
  rw [W_eq m n (sq_nonneg y),sqrt_sq (by linarith : 0 ≤ y),← lip] at t
  linarith only [t,b,mul_le_mul_of_nonneg_right (second_small s) (sq_nonneg (y^2-x^2))]

namespace Hex
variable (f : Hex F p) (z : I → E)

def sideEnergy (m n : ℝ) (i j : I) :=
  band m n (f.v i) (f.v j) / (commonSites F (f.v i) (f.v j)).card -
    if Diag (f.v i) (f.v j) then V m n (dist (f.v i) (f.v j))/4 else 0

lemma side_tangent (s : Steep m n) (h : nearBox A Q) (hp : p ∈ F) (hd : Deep n F p 15)
    (hB : 0 ≤ B) (hz : ∀ i j, dist (z i) (z j) = dist (f.v i) (f.v j))
    (he : ∀ i, ‖z i-step (shape A Q) i‖ ≤ 12000*√B) (i j : I) :
    layer (W m n) A Q i j + layer (slopeV m n) A Q i j * sqChange (step (shape A Q)) z i j
    - 1e-12*B ≤ f.sideEnergy m n i j := by
  have h₅ := hd.restrict p (r:=5) (by norm_num)
  have ht : 0 ≤ δ n ∧ δ n ≤ 0.000001 := ⟨(delta_bounds s).1.le,(delta_bounds s).2⟩
  have hb := f.diag_iff (a:=i) (b:=j) s hp h₅
  rw [f.hex] at hb
  by_cases d : D true i j = 24 ∨ D true i j = 27
  · have l : 24 ≤ D f.h i j := by rw [f.hex]; omega
    have r := f.dist_of_code Ground.l12 s h₅ hp l
    have u : dist (f.v i) (f.v j) ≤ 1.90 := by
      have t := f.compare h₅ Ground.l12 s hp ht h₅.local_error i j
      have a : (D f.h i j:ℝ) ≤ 27 := by exact_mod_cast (by rw [f.hex]; omega : D f.h i j ≤ 27)
      have e : dist (std f.h i) (std f.h j) ≤ 1.74 := by nlinarith [std_sq f.h i j]
      linarith [abs_le.mp t,ht.2]
    let x := shape A Q
    have t : |dist (f.v i) (f.v j)-dist (step x i) (step x j)| ≤ 24000*√B := by
      rw [← hz,abs_le]
      simp only [← dist_eq_norm_sub] at he
      change ∀ i, dist (z i) (step x i) ≤ _ at he
      constructor <;> linarith only [he i,he j,dist_triangle (z i) (step x i) (z j),
        dist_triangle (step x i) (z i) (step x j),dist_triangle (step x i) (z j) (step x j),
        dist_triangle (z i) (z j) (step x j),dist_comm (z i) (step x i),
        dist_comm (z j) (step x j),dist_triangle (step x i) (step x j) (z j)] 
    have a := higher_sq h i j d
    have y : 1.999 ≤ dist (step x i) (step x j)^2 ∧ dist (step x i) (step x j)^2 ≤ 4 := by
      unfold x
      rw [a]
      obtain ⟨_,_,_,_⟩ := h
      unfold third; split_ifs <;> constructor <;> linarith
    have b := higher_tangent s y.1 r u dist_nonneg (by nlinarith [y.2]) hB t
    unfold x at b
    rw [a] at b
    rw [sideEnergy,ite_eq_right (mt hb.mp (by omega)),sub_zero,band,
      ite_eq_left (And.intro (by linarith : 1.2 < dist (f.v i) (f.v j)) u),
      f.multiplicity Ground.l12 s (hd.restrict p (by norm_num)) hp (by omega : 9 < D f.h i j),
      f.hex,sqChange,hz,a]
    rcases d with d|d
    · norm_num [layer,sideWeight,d,Fan.mult] at b ⊢; linarith only [b,hB]
    · norm_num [layer,sideWeight,d,Fan.mult] at b ⊢
      split at b <;> rename_i e <;> simp [e] <;> linarith only [b,hB]
  · by_cases e : D true i j = 18
    · have b := hb.mpr e
      have h₁ : D f.h i j = 18 := f.hex.symm ▸ e
      rw [sideEnergy,ite_eq_left b,band,ite_eq_left (And.intro
        (by linarith [b.1] : 1.2 < dist (f.v i) (f.v j)) (by linarith [b.2] : dist (f.v i) (f.v j) ≤ 1.90)),
        f.common_four Ground.l12 s (hd.restrict p (by norm_num)) hp h₁]
      norm_num [layer,sideWeight,e]
      linarith
    · have a := f.pair_lower Ground.l12 s hp hd ht h₅.local_error i j
      rw [f.hex] at a
      rw [sideEnergy,ite_eq_right (mt hb.mp e)]
      simp only [layer,sideWeight,allowance,ite_eq_right e,ite_eq_right (not_or.mp d).1,
        ite_eq_right (not_or.mp d).2,zero_mul] at a ⊢
      linarith only [a,hB]

lemma side_total (s : Steep m n) (h : nearBox A Q) (hp : p ∈ F) (hd : Deep n F p 15)
    (hB : 0 ≤ B) (hz : ∀ i j, dist (z i) (z j) = dist (f.v i) (f.v j))
    (he : ∀ i, ‖z i-step (shape A Q) i‖ ≤ 12000*√B) :
    thirdRef m n A Q + (∑ i, ∑ j, layer (slopeV m n) A Q i j *
      sqChange (step (shape A Q)) z i j) - 1.44e-10*B ≤ cellTerms m n F p - secondRow m n F p := by
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    f.side_tangent z s h hp hd hB hz he i j
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    Nat.cast_ofNat,layer_sum] at t
  have e : cellTerms m n F p - secondRow m n F p = ∑ i, ∑ j, f.sideEnergy m n i j := by
    rw [cellTerms,secondRow,ite_eq_left hd,ite_eq_left hd,f.sum_radial,f.sum_radial,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [f.sum_radial,f.sum_radial,← sum_sub_distrib]; rfl
  rw [e]
  linarith only [t]
end Hex
end Mie.Star
