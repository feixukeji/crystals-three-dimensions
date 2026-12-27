import Ground.Statement
import Kepler.Text.Packing.PackDefs.Defs

/-! Change of unit from contact distance one to sphere radius one. -/
noncomputable section
open scoped Classical
namespace Ground

/-- Doubling maps both closed endpoints of the annulus exactly and
preserves each radial sum when the new radii are divided by two. -/
lemma double_annulus (V : Finset E) (p : Packing ↑V)
    (rad : ∀ v ∈ V, 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 1.26) :
    ∃ W : Finset E, Kepler.Packing ↑W ∧
      (∀ w ∈ W, 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * 1.26) ∧
      ∀ f : ℝ → ℝ, ∑ v ∈ V, f ‖v‖ = ∑ w ∈ W, f (‖w‖ / 2) := by
  let g (v : E) := (2:ℝ) • v
  have inj : Function.Injective g := smul_right_injective E (by norm_num : (2:ℝ) ≠ 0)
  have scale (v : E) : ‖g v‖ = 2 * ‖v‖ := by norm_num [g,norm_smul]
  refine ⟨V.image g,?_,?_,?_⟩
  · intro a ha b hb lt
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    apply congrArg g
    by_contra ne
    have h : 1 ≤ dist u v := p hu hv ne
    rw [dist_eq_norm_sub] at h lt
    have e : g u - g v = g (u-v) := (smul_sub _ _ _).symm
    rw [e,scale] at lt
    linarith
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    rw [scale]
    obtain ⟨lo,hi⟩ := rad v hv
    constructor <;> linarith
  · intro f
    rw [Finset.sum_image inj.injOn]
    exact Finset.sum_congr rfl fun v _ => congrArg f (by rw [scale]; ring)

open Kepler.Text

lemma l12_of_bound (h : ∀ W : Finset E, Kepler.Packing ↑W → (W : Set E) ⊆ ballAnnulus →
    ∑ w ∈ W, lmfun (‖w‖ / 2) ≤ 12) : L12 := by
  intro V p rad
  obtain ⟨W,hp,hr,scale⟩ := double_annulus V p rad
  have sub : (W : Set E) ⊆ ballAnnulus := by
    intro w hw
    obtain ⟨lo,hi⟩ := hr w hw
    exact ⟨Metric.mem_closedBall.mpr (by rwa [dist_zero_right]),
      fun h => lo.not_gt (by simpa using Metric.mem_ball.mp h)⟩
  have bound := h W hp sub
  rw [scale (fun r => (1.26-r)/0.26)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) bound
  intro w hw
  have le : ‖w‖ / 2 ≤ h0 := by unfold h0; linarith [(hr w hw).2]
  rw [lmfun,ite_eq_left le,h0]
  norm_num

end Ground
