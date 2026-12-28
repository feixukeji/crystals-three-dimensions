import Mie.Diagonal
import Mie.Position

noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E Rotation)
open Ground.Star Finset
namespace Mie
set_option maxHeartbeats 800000

variable {F : Finset E} {p : E} {m n ε : ℝ}

private lemma scalar_gram {r s d a : ℝ} (ht : 0 ≤ ε ∧ ε ≤ 0.000001)
    (hr : |r-1| ≤ ε) (hs : |s-1| ≤ ε)
    (he : 2*(1-a)*(r*s) = d^2-(r-s)^2) :
    (|d^2-1| ≤ 2.001*ε → |a-1/2| ≤ 2.1*ε) ∧ (|d^2-2| ≤ 12.2*ε → |a| ≤ 8.2*ε) := by
  obtain ⟨l,u⟩ := abs_le.mp hr
  obtain ⟨l',u'⟩ := abs_le.mp hs
  obtain ⟨hn,hu⟩ := ht
  have h₁ : 1-2*ε ≤ r*s := by
    have h := mul_le_mul (by linarith : 1-ε ≤ r) (by linarith : 1-ε ≤ s)
      (by linarith) (by linarith)
    nlinarith
  have h₂ : r*s ≤ 1+2.001*ε := by
    have h := mul_le_mul (by linarith : r ≤ 1+ε) (by linarith : s ≤ 1+ε)
      (by linarith) (by linarith)
    nlinarith
  have h₃ : (r-s)^2 ≤ 0.001*ε := by
    rw [← sq_abs]
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) (show |r-s| ≤ 2*ε from
      abs_le.mpr ⟨by linarith,by linarith⟩) 2)
    nlinarith
  have h₄ : 0.999*ε ≤ ε*(r*s) := by rw [mul_comm 0.999]; exact mul_le_mul_of_nonneg_left (by linarith) hn
  have hp : 0 < r*s := by linarith
  constructor <;> intro h <;> rw [abs_le] at h ⊢ <;> constructor <;>
    apply le_of_mul_le_mul_right _ hp <;> linarith only [h₁,h₂,h₃,h₄,hn,h,he,sq_nonneg (r-s)]

lemma Deep.gram (hd : Deep n F p 5) (H : Ground.L12) (s : Steep m n) (hp : p ∈ F)
    (f : Star.Fan F p) (ht : 0 ≤ ε ∧ ε ≤ 0.000001) (hl : LocalError ε F p) :
    Star.Gram f.h f.dir ε := by
  have hu (i) := hl p (mem_filter.mpr ⟨hp,by norm_num⟩) _ (f.member i)
  have est (i j) := scalar_gram ht (hu i) (hu j) (Star.projected (f.pos i) (f.pos j))
  refine ⟨ht.1,ht.2,fun i => by rw [real_inner_self_eq_norm_sq,f.unit,one_pow],
    ?_,?_,fun _ _ h => f.dlong h⟩
  · intro i j h
    have hv : AccurateAt ε F (f.v i) := hl _ (mem_filter.mpr
      ⟨(f.radial i).1,by linarith [(f.radial i).2.2]⟩)
    exact (est i j).1 (edge_sq ht hv (f.radial j).1 (f.bond.mpr h))
  · intro i j h
    obtain ⟨_,_,_,_,_,_,_,hu,_⟩ := hd.diagonal_error H s ht hl hp f h
    exact (est i j).2 hu

theorem Deep.fit (hd : Deep n F p 5) (H : Ground.L12) (s : Steep m n) (hp : p ∈ F)
    (f : Star.Fan F p) (ht : 0 ≤ ε ∧ ε ≤ 0.000001) (hl : LocalError ε F p) :
    ∃ Q : Rotation, ∀ i, dist (f.v i) (p+Q (std f.h i)) ≤ 113*ε := by
  obtain ⟨Q,hQ⟩ := (hd.gram H s hp f ht hl).position
  refine ⟨Q,fun i => ?_⟩
  have hm := hl p (mem_filter.mpr ⟨hp,by norm_num⟩) _ (f.member i)
  have e : f.v i-p = dist p (f.v i) • f.dir i := by
    have hv := f.pos i
    rw [dist_comm,dist_eq_norm_sub] at hv
    rw [Star.Fan.dir,Star.direction,dist_comm,dist_eq_norm_sub,smul_smul,mul_inv_cancel₀ hv.ne',one_smul]
  have hu : dist (f.v i-p) (f.dir i) ≤ ε := by
    rw [e,dist_eq_norm_sub,show dist p (f.v i) • f.dir i - f.dir i = (dist p (f.v i)-1) • f.dir i by rw [sub_smul,one_smul], norm_smul,f.unit,mul_one,Real.norm_eq_abs]
    exact hm
  have eq : dist (f.v i) (p+Q (std f.h i)) = dist (f.v i-p) (Q (std f.h i)) := by
    rw [dist_eq_norm_sub,dist_eq_norm_sub,sub_add_eq_sub_sub]
  rw [eq]
  exact (dist_triangle _ _ _).trans ((add_le_add hu (hQ i)).trans (by linarith))
end Mie
