import Mie.Bridges
import Mie.LinkTaylor

/-! Through ideal radius √3, two averages of squared first distances
suffice. The only translation used here exchanges a triangle with one
of its endpoints. -/
noncomputable section
open scoped Classical
open Ground (E Rotation)
open Ground.Star Finset Real
namespace Mie
open Hcp Mie.Star
set_option maxHeartbeats 1500000
variable {m n A Q a c : ℝ} {F : Finset E} {p : E}

def strainA (A : ℝ) (F : Finset E) (p : E) :=
  (∑ q ∈ first F p, if Horizontal F p q then dist p q^2-A else 0)/6
def strainQ (Q : ℝ) (F : Finset E) (p : E) :=
  (∑ q ∈ first F p, if Horizontal F p q then 0 else dist p q^2-Q)/6

def shellRate (m n A Q u v : ℝ) :=
  innerRate m n A Q u v + 18*slopeV m n (3*A)*u + 12*slopeV m n (2*A+Q)*(2*u+v)

lemma higher_slope (s : Steep m n) {x : ℝ} (h : 2.64 ≤ x) :
    |slopeV m n x| ≤ 1e-6*lip n := by
  have b := slope_bound s (by linarith : 1 ≤ x)
  rw [abs_of_nonneg b.1]
  exact b.2.trans ((mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by norm_num) h
    (by linarith [s.npos] : -(n/2) ≤ 0)) (sq_nonneg n)).trans (lipschitz_high s))

lemma shell_slopes (s : Steep m n) (h : nearBox A Q) :
    |slopeV m n (third A Q)| ≤ 1e-6*lip n ∧ |slopeV m n (3*A)| ≤ 1e-6*lip n ∧
      |slopeV m n (2*A+Q)| ≤ 1e-6*lip n := by
  obtain ⟨_,_,_,_⟩ := h
  exact ⟨higher_slope s (by unfold third; linarith),higher_slope s (by linarith),higher_slope s (by linarith)⟩

namespace Star.Hex
variable (f : Hex F p) (z : I → E)

lemma bridges_eq (s : Steep m n) (h : nearBox A Q) (hp : p ∈ F) (hd : Clear n F p 17)
    (hz : ∀ i j, dist (z i) (z j) = dist (f.v i) (f.v j)) (a c : ℝ) :
    bridges F A Q a c p = capWeight a c * capChange (step (shape A Q)) z +
      c * crossChange (step (shape A Q)) z := by
  have ht := shape_sq h
  have hq : inclineSq (shape A Q) = Q := by unfold inclineSq; rw [ht.1,ht.2]; ring
  rw [bridges,f.sum_radial,capChange,crossChange,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [f.sum_radial,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have b : Edge (f.v i) (f.v j) ↔ D true i j = 9 := by rw [f.bond,f.hex]
  have e : p ∈ commonSites F (f.v i) (f.v j) :=
    in_common.mpr ⟨hp,(f.radial i).2.symm,(f.radial j).2.symm⟩
  have hi : Horizontal F (f.v i) p ↔ i < 6 := Horizontal.swap.trans (f.flat i)
  by_cases d : D true i j = 9
  · have l := f.side_edge Ground.l12 s hp hd (b.mpr d)
    simp only [bridgeSet,mem_filter,e,b,d,true_and,bridge,targetSq,hi,l,capEdge,crossEdge,
      sqChange,hz,step_pair (shape A Q) i j (.inl d),ht.1,hq,ite_true]
    by_cases h₁ : i < 6 <;> by_cases h₂ : j < 6 <;> simp [h₁,h₂] <;> ring
  · simp [bridgeSet,b,d,capEdge,crossEdge]

lemma radial_eq (h : nearBox A Q) (m n : ℝ)
    (hz : ∀ i, ‖z i‖ = dist p (f.v i)) :
    let a := slopeV m n (third A Q)
    let b := slopeV m n (3*A)
    let c := slopeV m n (2*A+Q)
    response m n A Q F p + transferRow F A Q a c p +
      (∑ i, rootWeight a b c i * rootChange (step (shape A Q)) z i) =
    shellRate m n A Q (strainA A F p) (strainQ Q F p) := by
  intro a b c
  have ht := shape_sq h
  have hq : inclineSq (shape A Q) = Q := by unfold inclineSq; rw [ht.1,ht.2]; ring
  have t : shellRate m n A Q (strainA A F p) (strainQ Q F p) =
      (6*pressure m n A Q A - 8*a/3 + 18*b + 24*c) / 6 *
        (∑ q ∈ first F p, if Horizontal F p q then dist p q^2-A else 0) +
      (6*pressure m n A Q Q + 8*a + 12*c) / 6 *
        (∑ q ∈ first F p, if Horizontal F p q then 0 else dist p q^2-Q) := by
    unfold strainA strainQ shellRate innerRate a b c
    ring
  rw [t,response,transferRow,f.sum_radial,f.sum_radial,f.sum_radial,f.sum_radial,
    mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [targetSq,f.flat,rootWeight,rootChange,hz,step_length,ht.1,hq,capWeight]
  split <;> ring

lemma pullback (s : Steep m n) (h : BoxMin m n A Q) (hp : p ∈ F) (hd : Clear n F p 17) :
    ∃ U : Rotation, f.Aligned (shape A Q) U (12000*√(costBall n A Q F p)) := by
  let t := min 0.00001 (√(costBall n A Q F p))
  have ht : 0 ≤ t ∧ t ≤ 0.00001 := ⟨le_min (by norm_num) (sqrt_nonneg _),min_le_left _ _⟩
  have b := work_fit s h (hd.1.restrict p (by norm_num))
  have ht' := shape_sq h.1
  have hq : inclineSq (shape A Q) = Q := by unfold inclineSq; rw [ht'.1,ht'.2]; ring
  obtain ⟨U,hU⟩ := f.relaxed_fit Ground.l12 s hp hd (box_near h.1) ht
    (by rw [ht'.1,hq]; exact b)
  exact ⟨U,fun i => (hU i).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))⟩

end Star.Hex

theorem two_strains (s : Steep m n) (h : BoxMin m n A Q) (hp : p ∈ F) (hd : Clear n F p 80) :
    let a := slopeV m n (third A Q)
    let c := slopeV m n (2*A+Q)
    thirdRef m n A Q + shellRate m n A Q (strainA A F p) (strainQ Q F p) +
      bridges F A Q a c p - transferRow F A Q a c p - 1e-9*costBall n A Q F p ≤
    response m n A Q F p + cellTerms m n F p - secondRow m n F p := by
  obtain ⟨g,t⟩ := hd.fan (by norm_num) Ground.l12 s hp
  let f : Hex F p := ⟨g,t⟩
  have hd' := hd.restrict p (r:=17) (by norm_num)
  obtain ⟨U,hU⟩ := f.pullback s h hp hd'
  let z := fun i => U.symm (f.v i-p)
  have hz (i j) : dist (z i) (z j) = dist (f.v i) (f.v j) := by
    unfold z; rw [U.symm.isometry.dist_eq,dist_sub_right]
  have hv (i) : ‖z i‖ = dist p (f.v i) := by
    unfold z; rw [U.symm.norm_map,dist_comm,dist_eq_norm_sub]
  have he (i) : ‖z i-step (shape A Q) i‖ ≤ 12000*√(costBall n A Q F p) := by
    rw [← dist_eq_norm_sub,← U.isometry.dist_eq,show U (z i) = _ from U.apply_symm_apply _,
      dist_eq_norm_sub,← sub_add_eq_sub_sub,← dist_eq_norm_sub]
    exact hU i
  have hb := ball_nn n A Q F p
  have b := f.side_total z s h.1 hp (hd.1.restrict p (by norm_num)) hb hz he
  obtain ⟨l,r,u⟩ := shell_slopes s h.1
  have w : 1e-6 * lip n ≤ 5e-25 := by linarith only [lip_small s]
  have d := link_bound _ _ hb (l.trans w) (r.trans w) (u.trans w) he
  have e := f.radial_eq z h.1 m n hv
  have a := f.bridges_eq z s h.1 hp hd' hz (slopeV m n (third A Q)) (slopeV m n (2*A+Q))
  unfold layer at b
  dsimp only at e ⊢
  linarith only [e,a,b,d,hb]
end Mie
