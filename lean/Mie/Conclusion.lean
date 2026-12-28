import Mie.Cutoff

/-! The first two HCP strains give every global moment up to a
defect-controlled error. Apply the resulting bound at a minimizer. -/
noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
open Hcp
set_option maxHeartbeats 1500000
variable {m n A Q : ℝ} {F : Finset E}

theorem moments (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F) :
    MomentBound n A Q F := by
  obtain ⟨f⟩ := frames_exist s h F
  refine ⟨f.axes,f.framed,fun i _ => ?_⟩
  have d := sum_le_sum (s:=univ) fun l _ => sum_le_sum (s:=F) fun _ hp =>
    f.window_difference s h ha hp l i
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← sum_mul] at d
  simp only [sum_sub_distrib,f.window_sum ha,Nat.cast_ofNat] at d
  have ht := scale_one i
  have hn := reserve_nn n A Q F
  have b := f.moment_bound s h ha i
  unfold unitError at b
  linarith only [d,abs_le.mp b,mul_le_mul_of_nonneg_right (switching_sum ha n A Q)
    (show 0 ≤ scale i^18 by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 18 ≤ 188)) hn,
    mul_nonneg hn (show 0 ≤ scale i^18 by positivity)]

theorem bulk_estimate (s : Steep m n) (h : BoxMin m n A Q) : BulkBound m n A Q :=
  (distant_of_moments s h (fun _ ha => moments s h ha)).bulk s h

theorem global_defect (s : Steep m n) {x : Shape} (hx : ∀ y, e m n x ≤ e m n y)
    (ha : Apart 0.99 F) :
    e m n x * F.card + 0.38*gain n * ∑ p ∈ F, defect n x F p ≤ energy m n F := by
  obtain ⟨A,Q,h,rfl⟩ := low_enclosed Ground.l12 s ((hx 0).trans (ideal_upper s).le)
  have hm : BoxMin m n A Q := ⟨h,fun _ _ _ => hx _⟩
  exact (bulk_estimate s hm).quantitative s hm ha

theorem defect_at_min (s : Steep m n) {x : Shape} (hx : ∀ y, e m n x ≤ e m n y) :
    DefectBound m n x :=
  ⟨0.38*gain n,mul_pos (by norm_num) (gain_pos n),fun _ ha => global_defect s hx ha⟩

theorem defect_estimate : ∀ m n, Steep m n → ∃ x, DefectBound m n x := by
  intro m n s
  obtain ⟨x,hx,_⟩ := relaxation s
  exact ⟨x,defect_at_min s hx⟩

/-- Zero-temperature HCP crystallization, with uniqueness up to
Euclidean isometries among the periodic configurations in Statement. -/
theorem statement : Statement := of_defect_estimate defect_estimate

end Mie
