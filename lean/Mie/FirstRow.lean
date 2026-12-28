import Mie.Redistribute

noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
open Hcp
set_option maxHeartbeats 950000
variable {m n A Q T r : ℝ} {p q : E} {F : Finset E}

def response (m n A Q : ℝ) (F : Finset E) (p : E) :=
  ∑ q ∈ first F p, pressure m n A Q (targetSq F A Q p q) *
    (dist p q^2-targetSq F A Q p q)

def bulkResponse (m n A Q : ℝ) (F : Finset E) (p : E) :=
  if Clear n F p 80 then response m n A Q F p else 0

def referenceBond (m n A Q T : ℝ) :=
  W m n T + slopeV m n (A+Q)*(T-(A+Q)/2)

lemma reference_split (H : Ground.L12) (s : Steep m n) (hp : p ∈ F) (hd : Clear n F p 80) (g : ℝ → ℝ) :
    ∑ q ∈ first F p, g (targetSq F A Q p q) = 6*g A + 6*g Q := by
  obtain ⟨f,hf⟩ := hd.fan (by norm_num) H s hp
  rw [f.sum_radial]
  have eq (i : I) :
      g (targetSq F A Q p (f.v i)) = (if i < 6 then g A else 0) + (if ¬i < 6 then g Q else 0) := by
    simp only [targetSq,f.horizontal,hf,true_and]
    split <;> simp_all only [zero_add,add_zero]
  simp only [eq,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    show (univ.filter (fun i : I => i < 6)).card = 6 by decide +kernel,
    show (univ.filter (fun i : I => ¬i < 6)).card = 6 by decide +kernel]
  norm_num

lemma strong_edge (s : Steep m n) (h : BoxMin m n A Q) (et : T = A ∨ T = Q)
    (hr : |r-1| ≤ δ n) :
    referenceBond m n A Q T + pressure m n A Q T * (r^2-T) + 1000*(r^2-T)^2 ≤
    V m n r + slopeV m n (A+Q)*(r^2-(A+Q)/2) := by
  obtain ⟨ht,hu,_⟩ := h.compressed s et
  have r₁ : 0 < r := by linarith [abs_le.mp hr,(delta_bounds s).2]
  have r₂ : n*(r^2-1) ≤ 0.001 := by
    have e := (le_div_iff₀ s.npos).mp ((le_abs_self _).trans hr)
    have y : r ≤ 1.1 := by linarith [abs_le.mp hr,(delta_bounds s).2]
    linarith only [y,mul_le_mul_of_nonneg_right e (show 0 ≤ r+1 by positivity)]
  have w := first_tangent s ht hu (pow_pos r₁ 2) r₂
  rw [W_eq m n (sq_nonneg _),Real.sqrt_sq r₁.le] at w
  unfold referenceBond pressure
  linarith only [w]

lemma shallow_edge (s : Steep m n) (h : BoxMin m n A Q) (et : T = A ∨ T = Q)
    (hr : |r-1| ≤ δ n) :
    -1 - 0.005*lip n^2 + 900*(r^2-T)^2 ≤
    V m n r + slopeV m n (A+Q)*(r^2-(A+Q)/2) := by
  have hz := second_slope s h.1
  obtain ⟨ht,_,l,_⟩ := h.compressed s et
  have t : -1 ≤ W m n T := by rw [W_eq _ _ ht.le]; exact well s (Real.sqrt_pos.mpr ht)
  have u : -(lip n/1000) ≤ T-(A+Q)/2 := by
    linarith only [l,(h.compressed s (T:=A) (.inl rfl)).2.1,(h.compressed s (T:=Q) (.inr rfl)).2.1]
  have b : |pressure m n A Q T| ≤ lip n := by
    rcases et with rfl|rfl
    · linarith only [(h.pressures s).1,third_tiny h.1 s,hz.1,hz.2]
    · linarith only [(h.pressures s).2,third_tiny h.1 s,hz.1,hz.2]
  have pb := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at pb
  have d := strong_edge s h et hr
  unfold referenceBond at d
  linarith only [d,t,sq_nonneg (10*(r^2-T)+pressure m n A Q T/20),pb,
    mul_le_mul_of_nonneg_left u hz.1,mul_le_mul_of_nonneg_right hz.2 (lip_nn n),sq_nonneg (lip n)]

theorem first_row (s : Steep m n) (h : BoxMin m n A Q) (hp : p ∈ F) :
    firstSum m n A Q + 900*work n A Q F p + bulkResponse m n A Q F p -
      0.1*lip n^2*border n F p ≤
    -12 + loss m n F p - 0.901*badLoss m n F p +
      slopeV m n (A+Q)*radialRow n F p (A+Q) := by
  have b : firstSum m n A Q ≤ -12+0.024*lip n^2 := by
    unfold firstSum
    linarith only [(h.compressed s (T:=A) (.inl rfl)).2.2.2,(h.compressed s (T:=Q) (.inr rfl)).2.2.2]
  by_cases hg : Good n F p
  · rw [work,ite_eq_left hg,badLoss,bad,ite_eq_left hg,radialRow,ite_eq_left hg,loss,
      sum_add_distrib,sum_const,nsmul_eq_mul,hg.1,bulkResponse,border]
    push_cast
    by_cases hc : Clear n F p 80
    · rw [ite_eq_left hc,ite_eq_left hc,response]
      have d := sum_le_sum (s := first F p) fun q hq =>
        strong_edge s h (target_choice F A Q p q) (hg.2 q hq)
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
        reference_split Ground.l12 s hp hc] at d
      simp only [firstSum,referenceBond,deviation] at d ⊢
      linarith only [d,sum_nonneg (s := first F p) fun q _ =>
        sq_nonneg (dist p q^2-targetSq F A Q p q)]
    · rw [ite_eq_right hc,ite_eq_right hc]
      have d := sum_le_sum (s := first F p) fun q hq =>
        shallow_edge s h (target_choice F A Q p q) (hg.2 q hq)
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,hg.1] at d
      push_cast at d
      unfold deviation
      linarith only [d,b,sq_nonneg (lip n)]
  · have hc : ¬Clear n F p 80 := fun e => hg (e.1.self hp (by norm_num))
    rw [work,ite_eq_right hg,badLoss,bad,ite_eq_right hg,radialRow,ite_eq_right hg,bulkResponse,
      border,ite_eq_right hc,ite_eq_right hc]
    linarith only [b,loss_nn s F p,sq_nonneg (lip n)]

end Mie
