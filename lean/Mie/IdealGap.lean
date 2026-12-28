import Mie.Buffered
import Mie.Inversion

noncomputable section
open scoped Classical
open Ground (E)
open Finset
namespace Mie
open Mie.Star
variable {m n : ℝ} {F : Finset E} {x : Shape}
set_option maxHeartbeats 850000

def idealWeight (m n : ℝ) (F : Finset E) (p : E) :=
  nearbyBad n F p 15 + cubic n F p + 22*strain m n F p

lemma ideal_controls (s : Steep m n) (ha : Apart 0.99 F) :
    Controls n F 0 (idealWeight m n F) := by
  have nn (p) := nearby_nn n F p 15
  have cn (p) := cubic_nn n F p
  have sn (p) := strain_nn s F p
  have wn (p) : 0 ≤ idealWeight m n F p := by
    unfold idealWeight; linarith [nn p,cn p,sn p]
  refine ⟨wn,?_⟩
  intro p hp hw
  unfold idealWeight at hw
  have hd : Deep n F p 15 := by
    by_contra hn
    linarith [shallow hn,cn p,sn p]
  have hc : cubic n F p = 0 := by
    have hl : cubic n F p < 1 := by linarith [nn p,sn p]
    unfold cubic at hl ⊢
    split at hl
    · exact (lt_irrefl _ hl).elim
    · next h => exact ite_eq_right h
  refine ⟨hd.self hp (by norm_num),hc,fun f => ?_⟩
  obtain ⟨ε,hε,hl,hu⟩ := local_error_bound s ha hd
  obtain ⟨Q,hQ⟩ := f.ideal Ground.l12 s hp (hd.restrict p (by norm_num)) hε hl
  refine ⟨Q,fun i => (hQ i).trans ?_⟩
  apply (sq_le_sq₀ (by linarith [hε.1]) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (wn p),idealWeight]
  linarith only [nn p,cn p,hu,sq_nonneg ε]

lemma ideal_total (s : Steep m n) (ha : Apart 0.99 F) :
    floorValue m n * F.card + 0.99*gain n * ∑ p ∈ F, idealWeight m n F p ≤
      energy m n F := by
  have hb : (∑ p ∈ F, nearbyBad n F p 15) ≤ 31000 * ∑ p ∈ F, bad n F p :=
    reorder (bad_nn n F) (fun p => by linarith only [around_bound ha p (by norm_num : (0:ℝ) ≤ 15)])
  have hl : (∑ p ∈ F, strain m n F p) ≤ 130 * ∑ p ∈ F, loss m n F p :=
    reorder (loss_nn s F) (fun q => by linarith only [around_bound ha q (by norm_num : (0:ℝ)≤2)])
  have u := sum_nonneg (s := F) (fun p _ => bad_nn n F p)
  have v := sum_nonneg (s := F) (fun p _ => loss_nn s F p)
  simp only [idealWeight,sum_add_distrib,← mul_sum]
  linarith only [selection Ground.l12 s ha,u,v,
    mul_le_mul_of_nonneg_left hb (gain_pos n).le,mul_le_mul_of_nonneg_left hl (gain_pos n).le,
    mul_le_mul_of_nonneg_right (gain_tiny s) u,mul_le_mul_of_nonneg_right (gain_tiny s) v]

theorem ideal_frameBound (s : Steep m n) : FrameBound m n (floorValue m n) 0 :=
  ⟨0.99*gain n,mul_pos (by norm_num) (gain_pos _),fun _ ha =>
    ⟨_,ideal_controls s ha,ideal_total s ha⟩⟩

/-- At the current floor the finite estimate pays a local penalty
detecting every failure of an exact ideal HCP patch at any fixed radius. -/
theorem ideal_buffered (s : Steep m n) : BufferedGap m n (floorValue m n) 0 :=
  (ideal_frameBound s).buffered Ground.l12 s small_zero

lemma small_min (s : Steep m n) (hx : ∀ y, e m n x ≤ e m n y) : SmallShape x := by
  obtain ⟨A,Q,hb,rfl⟩ := Hcp.low_enclosed Ground.l12 s ((hx 0).trans (Hcp.ideal_upper s).le)
  obtain ⟨ha,hb'⟩ := Hcp.shape_sq hb
  obtain ⟨l,u,r,t⟩ := hb
  unfold SmallShape
  rw [abs_le,abs_le]
  have h₁ := a_pos (Hcp.shape A Q)
  have h₂ := b_pos (Hcp.shape A Q)
  constructor <;> constructor <;> nlinarith

theorem FrameBound.equilibrium (h : FrameBound m n (e m n x) x) (s : Steep m n) :
    Equilibrium m n x := by
  have hf : SeparatedBound m n (e m n x) := by
    obtain ⟨η,hη,h⟩ := h
    intro F _ ha
    obtain ⟨w,hw,he⟩ := h F ha
    exact (le_add_of_nonneg_right (mul_nonneg hη.le (sum_nonneg (fun _ _ => hw.1 _)))).trans he
  exact (h.buffered Ground.l12 s (small_min s ((hf.finite s).le_crystal s))).equilibrium s

theorem of_frame_estimate (h : ∀ m n, Steep m n → ∃ x, FrameBound m n (e m n x) x) :
    Statement := by
  intro m n s
  obtain ⟨x,hx⟩ := h m n s
  exact ⟨x,hx.equilibrium s⟩
end Mie
