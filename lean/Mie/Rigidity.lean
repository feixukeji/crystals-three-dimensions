import Mie.Imports
import Mie.HCP
import Mie.Packing

/-! An exact match on arbitrarily large balls about one site fixes
the whole configuration. There are only finitely many candidate frames. -/
noncomputable section
open scoped Classical
open Ground Filter
namespace Mie
variable {X : Set E} {p : E} {x : Shape} {R : ℝ}

def patch (X : Set E) (p : E) (R : ℝ) := {z : E | ‖z‖ ≤ R ∧ p+z ∈ X}

def Fits (x : Shape) (R : ℝ) (B : Set E) (Q : Rotation) :=
  ∀ y : E, ‖y‖ ≤ R → (y ∈ P x ↔ Q y ∈ B)

lemma finite_ball (hs : Apart 0.98 X) (p : E) (hR : 0 ≤ R) :
    {y ∈ X | dist p y ≤ R}.Finite := by
  by_contra h
  obtain ⟨k,hk⟩ := exists_nat_gt ((0.98+2*R)^3/0.98^3)
  obtain ⟨T,hT,hc⟩ := Set.Infinite.exists_subset_card_eq h k
  have ha : Apart 0.98 T := hs.mono (fun _ h => (hT h).1)
  have b := ball_count (by norm_num) hR p ha (fun _ h => (hT h).2)
  rw [hc] at b
  exact ((div_lt_iff₀ (by norm_num : (0:ℝ) < 0.98^3)).mp hk).not_ge b

lemma rotation_ext {Q T : Rotation} (hu : Q (u x) = T (u x)) (hv : Q (v x) = T (v x))
    (hw : Q (w x) = T (w x)) : Q = T := by
  have e : Q.toLinearEquiv.toLinearMap = T.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext_on (span_lat x)
    rintro _ ⟨i,j,k,rfl⟩
    change Q _ = T _
    simp only [map_add,map_zsmul,hu,hv,hw]
  exact DFunLike.ext _ _ fun y => LinearMap.congr_fun e y

def frameRadius (x : Shape) := max ‖u x‖ (max ‖v x‖ ‖w x‖)

lemma finite_frames (hs : Apart 0.98 X) (p : E) (x : Shape) :
    {Q : Rotation | Fits x (frameRadius x) (patch X p (frameRadius x)) Q}.Finite := by
  let r := frameRadius x
  have hu : ‖u x‖ ≤ r := le_max_left _ _
  have hv : ‖v x‖ ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have hw : ‖w x‖ ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb := finite_ball hs p ((norm_nonneg _).trans hu)
  apply (hb.prod (hb.prod hb)).of_injOn
    (f := fun Q : Rotation => (p+Q (u x),p+Q (v x),p+Q (w x)))
  · intro Q hQ
    have mem (z : E) (hz : ‖z‖ ≤ r) (hm : z ∈ lat x) :
        p+Q z ∈ {y ∈ X | dist p y ≤ r} := by
      have h := (hQ z hz).mp (P_mem.mpr (.inl hm))
      exact ⟨h.2,by simpa [dist_eq_norm_sub] using hz⟩
    exact ⟨mem _ hu ⟨1,0,0,by simp⟩,mem _ hv ⟨0,1,0,by simp⟩,mem _ hw ⟨0,0,1,by simp⟩⟩
  · intro Q _ T _ eq
    simp only [Prod.mk.injEq,add_right_inj] at eq
    exact rotation_ext eq.1 eq.2.1 eq.2.2

lemma fits_iff (Q : Rotation) :
    Fits x R (patch X p R) Q ↔ ∀ y, ‖y‖ ≤ R → (y ∈ P x ↔ p+Q y ∈ X) := by
  simp only [Fits,patch,Set.mem_ofPred_eq,Q.norm_map]
  exact ⟨fun f y h => by simpa [h] using f y h,fun f y h => by simpa [h] using f y h⟩

theorem rigid_of_fits (hs : Apart 0.98 X) (p : E)
    (h : ∀ R : ℝ, 0 ≤ R → ∃ Q, Fits x R (patch X p R) Q) : Congruent X x := by
  let A := {Q : Rotation | Fits x (frameRadius x) (patch X p (frameRadius x)) Q}
  have a : ∃ᶠ R : ℝ in atTop, ∃ Q ∈ A, Fits x R (patch X p R) Q := by
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (frameRadius x)] with R hr
    obtain ⟨Q,hQ⟩ := h R (le_trans ((norm_nonneg _).trans (le_max_left _ _)) hr)
    exact ⟨Q,(fits_iff _).mpr (fun y hy => (fits_iff _).mp hQ y (hy.trans hr)),hQ⟩
  obtain ⟨Q,_,hf⟩ := (finite_frames hs p x).frequently_exists.mp a
  have he (y : E) : y ∈ P x ↔ p+Q y ∈ X := by
    obtain ⟨R,hr,hQ⟩ := hf.forall_exists_of_atTop ‖y‖
    exact (fits_iff _).mp hQ y hr
  refine ⟨p,Q,Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    exact ⟨Q.symm (z-p),(he _).mpr (by simpa),by simp⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (he _).mp hz

end Mie
