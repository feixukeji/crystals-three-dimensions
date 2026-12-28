import Mie.Work

noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset Real
namespace Mie
open Hcp
set_option maxHeartbeats 1100000

def secondRow (m n : ℝ) (F : Finset E) (p : E) :=
  if Deep n F p 15 then
    ∑ i ∈ first F p, ∑ j ∈ first F p, if Diag i j then V m n (dist i j)/4 else 0
  else 0

variable {m n A Q : ℝ} {p i j u v k : E} {F : Finset E}

lemma square_errors (s : Steep m n) (h : BoxMin m n A Q)
    (hp : p ∈ F) (hd : Deep n F p 5) (hi : i ∈ first F p) (hj : j ∈ first F p)
    (hu : u ∈ first F p) (hv : v ∈ first F p) (sq : Square i j u v) :
    (dist i j^2-(A+Q))^2 ≤ 1300*costBall n A Q F p ∧
    (dist u v^2-(A+Q))^2 ≤ 1300*costBall n A Q F p ∧
    ‖(Axis.of i j).c-(Axis.of u v).c‖^2 ≤ 70*costBall n A Q F p ∧
    1.999 ≤ dist i j^2 ∧ 1.999 ≤ dist u v^2 := by
  obtain ⟨k,hk,oc⟩ := hd.complete Ground.l12 s hp hi hj hu hv sq
  have mi := (first_mem.mp hi).1.2
  have mj := (first_mem.mp hj).1.2
  have mu := (first_mem.mp hu).1.2
  have mv := (first_mem.mp hv).1.2
  let w := √(costBall n A Q F p)
  have hw : 0 ≤ w := sqrt_nonneg _
  have he : w^2 = costBall n A Q F p := sq_sqrt (ball_nn _ _ _ _ _)
  by_cases hc : Clear n F p 80
  · let σ := min 0.00001 w
    have hl : 0 ≤ σ := le_min (by norm_num) hw
    have hh : σ ≤ 0.00001 := min_le_left _ _
    have fit := work_fit s h hd
    obtain ⟨a,ab,bc,ca⟩ := oc.relaxed Ground.l12 s (hc.restrict _ (by norm_num)) fit hp hk mi mj mu mv
    have t := Axis.balanced_recover a.cycle bc ca ab hh
    have r := Axis.balanced_recover a.cycle.cycle ca ab bc hh
    simp only [Axis.plus_of,Axis.minus_of] at t r
    have g := Axis.centers a.cycle bc ca ab
    change _ ≤ 4*σ^2 at g
    have l : σ^2 ≤ w^2 := pow_le_pow_left₀ hl (min_le_right _ _) _
    have e {z : ℝ} (b : |z-(A+Q)| ≤ 7*σ) :
        (z-(A+Q))^2 ≤ 1300*costBall n A Q F p ∧ 1.999 ≤ z := by
      have d := pow_le_pow_left₀ (abs_nonneg _) b 2
      rw [sq_abs] at d
      exact ⟨by linarith only [he,l,d,sq_nonneg w],
        by linarith only [abs_le.mp b,h.1.1,h.1.2.2.1,hh]⟩
    exact ⟨(e t).1,(e r).1,by linarith only [g,l,he,sq_nonneg w],(e t).2,(e r).2⟩
  · obtain ⟨ε,ht,hl,hb,hz⟩ := shallow_fit s h hd hc
    have g {y : E} (hy : y ∈ first F p) : AccurateAt ε F y :=
      hl y (mem_filter.mpr ⟨(first_mem.mp hy).1.2,by linarith [(first_mem.mp hy).2]⟩)
    have gk := hl k (mem_filter.mpr ⟨hk,by linarith [oc.left.ij.2]⟩)
    obtain ⟨_,t,r,_,c,_⟩ := oc.bounds ht (hl p (mem_filter.mpr ⟨hp,by norm_num⟩))
      gk (g hi) (g hj) mi mj mu mv
    have e {z : ℝ} (b : |z-2| ≤ 12.2*ε) :
        (z-(A+Q))^2 ≤ 1300*costBall n A Q F p ∧ 1.999 ≤ z := by
      have d := pow_le_pow_left₀ (abs_nonneg _) b 2
      have f := pow_le_pow_left₀ (abs_nonneg _) hz 2
      rw [sq_abs] at d
      rw [sq_abs,sq_sqrt (ball_nn _ _ _ _ _)] at f
      exact ⟨by linarith only [hb,d,f,sq_nonneg (z-2+(A+Q-2)),ball_nn n A Q F p],
        by linarith only [abs_le.mp b,ht.2]⟩
    refine ⟨(e t).1,(e r).1,?_,(e t).2,(e r).2⟩
    simp only [Axis.of,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    linarith only [hb,pow_le_pow_left₀ (norm_nonneg _) c 2,ball_nn n A Q F p]

lemma square_lower (s : Steep m n) (h : BoxMin m n A Q)
    (hp : p ∈ F) (hd : Deep n F p 5) (hi : i ∈ first F p) (hj : j ∈ first F p)
    (hu : u ∈ first F p) (hv : v ∈ first F p) (sq : Square i j u v) :
    2*W m n (A+Q) + slopeV m n (A+Q) *
      (deviation (A+Q) i u + deviation (A+Q) i v + deviation (A+Q) j u + deviation (A+Q) j v)
      - 3e-19 * costBall n A Q F p ≤ V m n (dist i j) + V m n (dist u v) := by
  obtain ⟨b,c,d,e,f⟩ := square_errors s h hp hd hi hj hu hv sq
  have hb := ball_nn n A Q F p
  have g := second_slope s h.1
  have l {z : ℝ} (hz : 0 ≤ z) (hz' : 1.999 ≤ z^2) (hu : (z^2-(A+Q))^2 ≤ 1300*costBall n A Q F p) :
      W m n (A+Q) + slopeV m n (A+Q)*(z^2-(A+Q)) - 1.3e-19*costBall n A Q F p ≤ V m n z := by
    have t := tangent_lower s (by norm_num) (by linarith [h.1.1,h.1.2.2.1] : 1.999 ≤ A+Q) hz'
    rw [W_eq m n (sq_nonneg _),sqrt_sq hz,← lip] at t
    linarith only [t,hu,mul_le_mul_of_nonneg_right (second_small s) (sq_nonneg (z^2-(A+Q)))]
  have eq := Axis.double_sum (Axis.of i j) (Axis.of u v)
  rw [Axis.four,Axis.plus_of,Axis.plus_of,Axis.minus_of,Axis.minus_of] at eq
  have hh : dist i u^2+dist i v^2+dist j u^2+dist j v^2 ≤
      dist i j^2+dist u v^2+280*costBall n A Q F p := by
    linarith only [eq,Axis.length i j,Axis.length u v,d]
  unfold deviation
  linarith only [l dist_nonneg e b,l dist_nonneg f c,mul_le_mul_of_nonneg_left hh g.1,
    mul_le_mul_of_nonneg_right (g.2.trans (lip_small s)) hb,hb]

namespace Star.Fan
variable (f : Fan F p) {a b : I}
lemma diag_iff (s : Steep m n) (hp : p ∈ F) (hd : Deep n F p 5) :
    Diag (f.v a) (f.v b) ↔ D f.h a b = 18 := by
  refine ⟨fun t => ?_,f.diagonal⟩
  have l := (Star.distinct f.h a b (fun e => t.ne (by rw [e]))).resolve_left
    (fun e => by linarith [t.1,(f.bond.mpr e).2])
  have r : D f.h a b < 24 := by
    by_contra! g
    linarith [t.2,f.dist_of_code Ground.l12 s hd hp g]
  have := (Star.dist_codes f.h a b).2
  omega

lemma second_eq (s : Steep m n) (hp : p ∈ F) (hd : Deep n F p 15) :
    secondRow m n F p =
    ∑ ij ∈ orderedShell f.h 18, V m n (dist (f.v ij.1) (f.v ij.2))/4 := by
  rw [secondRow,ite_eq_left hd,orderedShell,sum_filter,Fintype.sum_prod_type,f.sum_radial]
  apply sum_congr rfl
  intro i _
  rw [f.sum_radial]
  simp only [f.diag_iff s hp (hd.restrict p (by norm_num))]

include f in
theorem second_lower (s : Steep m n) (h : BoxMin m n A Q) (hp : p ∈ F) (hd : Deep n F p 15) :
    6*W m n (A+Q) + slopeV m n (A+Q)/4 * equator F p (A+Q) -
      1e-18*costBall n A Q F p ≤ secondRow m n F p := by
  let g := fun z : I × I => V m n (dist (f.v z.1) (f.v z.2))/4 -
    W m n (A+Q)/4 - slopeV m n (A+Q)/4 * f.arm (A+Q) z
  have t : -6*(1.5e-19*costBall n A Q F p) ≤ ∑ z ∈ orderedShell f.h 18, g z := by
    apply f.paired
    intro i j u v dij duv c₁ c₂ c₃ c₄ sq
    have nij : i ≠ j := fun e => sq.ij.ne (by rw [e])
    have nuv : u ≠ v := fun e => sq.uv.ne (by rw [e])
    have r := square_lower s h hp (hd.restrict p (by norm_num))
      (f.member i) (f.member j) (f.member u) (f.member v) sq
    simp only [g,arm,c₁,c₂,c₃,c₄,sum_insert,mem_singleton,nij,nuv,not_false_eq_true,sum_singleton]
    simp only [deviation,dist_comm (f.v j) (f.v i),dist_comm (f.v v) (f.v u),
      dist_comm (f.v u) (f.v i),dist_comm (f.v u) (f.v j),dist_comm (f.v v) (f.v i),
      dist_comm (f.v v) (f.v j)]
    unfold deviation at r
    linarith only [r]
  simp only [g,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,(shell_counts _).2.1,
    f.arm_total,← f.second_eq s hp hd] at t
  push_cast at t
  linarith only [t,ball_nn n A Q F p]
end Star.Fan
end Mie
