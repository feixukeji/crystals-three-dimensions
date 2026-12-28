import Mie.Chart

/-! Observe the closed ball of radius R+1 and test the closed ball of
radius R. This allows a site on the test sphere to be matched to a
slightly more distant observed site. -/
noncomputable section
open scoped Classical
open Ground (E Rotation)
open Filter Topology
namespace Mie
open Mie.Star
set_option maxHeartbeats 800000

lemma rotation_subseq (Q : ℕ → Rotation) :
    ∃ T : Rotation, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ y, Tendsto (fun j => Q (φ j) y) atTop (𝓝 (T y)) := by
  let f (j : ℕ) := (Q j).toLinearIsometry.toContinuousLinearMap
  have h (j) : f j ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (Q j).toLinearIsometry.norm_toContinuousLinearMap_le
  obtain ⟨A,_,φ,hφ,lim⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) 1).tendsto_subseq h
  have point (y : E) : Tendsto (fun j => Q (φ j) y) atTop (𝓝 (A y)) := by
    have hc : Continuous (fun L : E →L[ℝ] E => L y) := by fun_prop
    exact (hc.tendsto A).comp lim
  have iso (y : E) : ‖A y‖ = ‖y‖ := by
    have l := (point y).norm
    simp only [LinearIsometryEquiv.norm_map] at l
    exact tendsto_nhds_unique l tendsto_const_nhds
  let U : E →ₗᵢ[ℝ] E := ⟨A.toLinearMap,iso⟩
  exact ⟨U.toLinearIsometryEquiv rfl,φ,hφ,point⟩

def Test (x : Shape) (R : ℝ) (B : Set E) (Q : Rotation) (d : ℝ) :=
  (∀ y ∈ P x, ‖y‖ ≤ R → ∃ z ∈ B, dist z (Q y) ≤ d) ∧
  (∀ z ∈ B, ‖z‖ ≤ R → ∃ y ∈ P x, ‖y‖ ≤ R+1 ∧ dist z (Q y) ≤ d)

variable {x : Shape} {R S d : ℝ} {B : Set E} {F : Finset E} {p : E} {Q : Rotation}

lemma Star.Matched.test (h : Matched F p x Q S d) (hr : R ≤ S) (hd : d ≤ 1) :
    Test x R (patch F p (R+1)) Q d := by
  constructor
  · intro y hm hy
    obtain ⟨q,hq,he⟩ := h.1 y hm (hy.trans hr)
    have eq : dist (q-p) (Q y) ≤ d := by
      rw [← dist_add_left p,add_sub_cancel]; exact he
    have hb := norm_sub_norm_le (q-p) (Q y)
    rw [Q.norm_map,← dist_eq_norm_sub (q-p) (Q y)] at hb
    exact ⟨q-p,⟨by linarith,by simpa⟩,eq⟩
  · intro z hz hR
    obtain ⟨y,hy,he⟩ := h.2 _ hz.2 (by simpa [dist_eq_norm_sub] using hR.trans hr)
    rw [dist_add_left] at he
    have hb := norm_sub_norm_le (Q y) z
    rw [Q.norm_map,← dist_eq_norm_sub,dist_comm] at hb
    exact ⟨y,hy,by linarith,he⟩

lemma small_apart (hx : SmallShape x) : Apart 0.98 (P x) := by
  intro y hy z hz ne
  exact le_trans (le_min (by linarith [(abs_le.mp hx.1).1]) (by linarith [(abs_le.mp hx.2).1]))
    (P_dist hy hz ne)

lemma test_limit (hx : SmallShape x) (hR : 0 ≤ R) (hb : B.Finite)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ j, ∃ Q, Test x R B Q (u j)) : ∃ Q, Fits x R B Q := by
  choose Q hQ using h
  obtain ⟨T,φ,hφ,lim⟩ := rotation_subseq Q
  have hl := hu.comp hφ.tendsto_atTop
  have same (z y : E) (h : ∃ᶠ j in atTop, dist z (Q (φ j) y) ≤ u (φ j)) : z = T y :=
    dist_le_zero.mp (le_of_tendsto_of_tendsto_of_frequently (tendsto_const_nhds.dist (lim y)) hl h)
  refine ⟨T,fun y hy => ⟨fun hm => ?_,fun ht => ?_⟩⟩
  · have h : ∃ᶠ j in atTop, ∃ z ∈ B, dist z (Q (φ j) y) ≤ u (φ j) :=
      (Eventually.of_forall (fun j => (hQ (φ j)).1 y hm hy)).frequently
    obtain ⟨z,hz,hf⟩ := hb.frequently_exists.mp h
    exact same _ _ hf ▸ hz
  · let D := {z ∈ P x | dist (0:E) z ≤ R+1}
    have hf : D.Finite := finite_ball (small_apart hx) _ (by linarith)
    have h : ∃ᶠ j in atTop, ∃ z ∈ D, dist (T y) (Q (φ j) z) ≤ u (φ j) := by
      apply Eventually.frequently
      apply Eventually.of_forall
      intro j
      obtain ⟨z,hz,hr,hd⟩ := (hQ (φ j)).2 (T y) ht (by simpa)
      exact ⟨z,⟨hz,by simpa⟩,hd⟩
    obtain ⟨z,hz,he⟩ := hf.frequently_exists.mp h
    exact (T.injective (same _ _ he)).symm ▸ hz.1

def admissible (x : Shape) (R : ℝ) (B : Set E) :=
  {d : ℝ | 0 ≤ d ∧ (1 ≤ d ∨ (B.Finite ∧ ∃ Q, Test x R B Q d))}

def mismatch (x : Shape) (R : ℝ) (B : Set E) := sInf (admissible x R B)

lemma admissible_one (x : Shape) (R : ℝ) (B : Set E) : 1 ∈ admissible x R B :=
  ⟨zero_le_one,.inl le_rfl⟩

lemma mismatch_nn (x : Shape) (R : ℝ) (B : Set E) : 0 ≤ mismatch x R B :=
  le_csInf ⟨1,admissible_one _ _ _⟩ (fun _ h => h.1)

lemma mismatch_le (h : d ∈ admissible x R B) : mismatch x R B ≤ d :=
  csInf_le ⟨0,fun _ h => h.1⟩ h

lemma mismatch_zero (hx : SmallShape x) (hR : 0 ≤ R) (h : mismatch x R B = 0) :
    ∃ Q, Fits x R B Q := by
  obtain ⟨u,_,hu,hl⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0:ℝ) < 1)
  have near (j : ℕ) : B.Finite ∧ ∃ Q, Test x R B Q (u j) := by
    have ht : sInf (admissible x R B) < u j := h.trans_lt (hu j).1
    obtain ⟨d,hd,lt⟩ := exists_lt_of_csInf_lt ⟨1,admissible_one _ _ _⟩ ht
    obtain ⟨hb,Q,hq⟩ := hd.2.resolve_left (lt.trans (hu j).2).not_ge
    refine ⟨hb,Q,?_,?_⟩
    · intro y hy hr
      obtain ⟨z,hz,he⟩ := hq.1 y hy hr
      exact ⟨z,hz,he.trans lt.le⟩
    · intro z hz hr
      obtain ⟨y,hy,hr,he⟩ := hq.2 z hz hr
      exact ⟨y,hy,hr,he.trans lt.le⟩
  exact test_limit hx hR (near 0).1 u hl (fun j => (near j).2)

lemma patch_finite (F : Finset E) (p : E) (R : ℝ) : (patch F p R).Finite := by
  apply (F.finite_toSet.image (fun y => y-p)).subset
  exact fun z hz => ⟨p+z,hz.2,by simp⟩
end Mie
