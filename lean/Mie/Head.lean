import Mie.Angles
import Mie.Reserve

/-! The five distinguished boxes have zero polar width. Separate them
from pairs involving the belt, so all grid certificates remain unchanged. -/
noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E)
open Ground.Star Finset Real
namespace Mie.Star
set_option maxHeartbeats 1000000

def Accept (a b : Box) (t : ℝ) :=
  (Close t → short a b) ∧ (t ≤ 0.20624 → long a b)

lemma cos_link : C 12000 = -1/2 := by
  rw [C,show rad 12000 = π-π/3 by unfold rad; ring,cos_pi_sub,cos_pi_div_three]; ring

lemma sin_link : S 12000 * S 12000 = 3/4 := by
  have h := cos_sq_add_sin_sq (rad 12000)
  have t := cos_link
  unfold C at t
  rw [t] at h
  unfold S; linarith

lemma grid_cos : 0.3334 < C 7052 ∧ C 7053 < 0.33332 ∧ C 9335 < -0.05843 := by
  have l := approx_bound 7052000 (by decide) (by decide)
  have h := approx_bound 7053000 (by decide) (by decide)
  have e := approx_bound 8665000 (by decide) (by decide)
  rw [show approx 7052000 = 33347779 by decide +kernel,abs_le] at l
  rw [show approx 7053000 = 33331324 by decide +kernel,abs_le] at h
  rw [show approx 8665000 = 5843522 by decide +kernel,abs_le] at e
  norm_num at l h e
  have a : C 9335 = - C 8665 := by
    rw [C,C,show rad 9335 = π-rad 8665 by unfold rad; ring,cos_pi_sub]
  exact ⟨by linarith,by linarith,by linarith⟩

lemma corner_limits {a b : Box} (ha : valid a) (hb : valid b) :
    value (lower a b) ≤ sph a.x b.x (du a b) ∧ sph a.x b.x (dl a b) ≤ value (upper a b) := by
  have l := corner_lo ha hb (.inl rfl) (.inl rfl)
  have u := corner_hi ha hb (.inl rfl) (.inl rfl)
  unfold lower upper value error
  unfold value at l u
  push_cast
  constructor <;> linarith [sq_nonneg (a.w:ℝ),sq_nonneg (b.w:ℝ)]

lemma pole_pair {a b : Box} {t : ℝ} (ha : valid a) (hb : valid b) (ht : Close t)
    (he : (a.x=18000 ∧ b.x=12000) ∨ (a.x=12000 ∧ b.x=18000)) : Accept a b t := by
  have h := corner_limits ha hb
  have c : C 18000 = -1 := by rw [C,rad_half,cos_pi]
  have s : S 18000 = 0 := by rw [S,rad_half,sin_pi]
  refine ⟨fun _ => bound_short (t := 1/2) ?_ ?_ rfl, fun h => False.elim (by linarith [ht.1])⟩
  all_goals
    rcases he with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] at h <;>
      norm_num [sph,c,s,cos_link] at h <;> linarith

variable {V : Finset E} {p u v : E} {x y : E → ℝ} {a b : Box}

lemma link_pair (s : Polar V p x y) (hu : u ∈ adj V p) (hv : v ∈ adj V p)
    (ha : valid a) (hb : valid b) (ia : Inside a 12000 (y u)) (ib : Inside b 12000 (y v))
    (ax : a.x = 12000) (bx : b.x = 12000) : Accept a b ⟪u,v⟫ := by
  have hl := corner_limits ha hb
  rw [ax,bx] at hl
  norm_num only [Nat.cast_ofNat,sph,cos_link,sin_link] at hl
  have A := (mem_filter.mp hu).1
  have B := (mem_filter.mp hv).1
  obtain ⟨l,h⟩ := circ_bounds ha.2 hb.2 ia ib (s.west _ A) (s.west _ B)
    (s.east _ A).le (s.east _ B).le
  have dule : (du a b:ℝ) ≤ 18000 := by exact_mod_cast (show du a b ≤ 18000 from min_le_left _ _)
  have dlnn := Nat.cast_nonneg (α := ℝ) (dl a b)
  have lo : 0 ≤ circ (y u-y v) := dlnn.trans l
  have hi := h.trans dule
  have lt (i : ℕ) (hi' : i ≤ 18000) (h₁ : C (y u-y v) < C i) : (i:ℝ) < du a b := by
    apply lt_of_lt_of_le _ h
    rw [← cosine_arc] at h₁
    by_contra! ht
    rcases ht.eq_or_lt with e|e
    · rw [e] at h₁; exact lt_irrefl _ h₁
    · have hh : (i:ℝ) ≤ 18000 := by
        exact_mod_cast hi'
      exact (c_cos lo hh e).not_ge h₁.le
  constructor
  · intro ht
    obtain ⟨h₁,h₂⟩ := (link_cos s hu hv).1 ht
    have dm : 7052 < du a b := by
      exact_mod_cast (show ((7052:ℕ):ℝ) < du a b from lt _ (by decide) (by push_cast; linarith [grid_cos.1]))
    have dn : dl a b < 7053 := by
      have he : (dl a b:ℝ) < 7053 := by
        apply lt_of_le_of_lt l
        by_contra! hn
        rw [← cosine_arc] at h₁
        rcases hn.eq_or_lt with e|e
        · rw [← e] at h₁; linarith [grid_cos.2.1]
        · linarith [c_cos (by norm_num) hi e,grid_cos.2.1]
      exact_mod_cast he
    have cl : C (du a b) ≤ C 7053 := cos_le_cos_of_nonneg_of_le_pi
      (by simpa using rad_le.mpr (by norm_num : (0:ℝ) ≤ 7053))
      (by simpa using rad_le.mpr dule)
      (rad_le.mpr (by exact_mod_cast (show 7053 ≤ du a b by omega)))
    have ch : C 7052 ≤ C (dl a b) := cos_le_cos_of_nonneg_of_le_pi
      (by simpa using rad_le.mpr dlnn)
      (by simpa using rad_le.mpr (by norm_num : (7052:ℝ) ≤ 18000))
      (rad_le.mpr (by exact_mod_cast (show dl a b ≤ 7052 by omega)))
    exact bound_short (t := 1/2) (by linarith [grid_cos]) (by linarith [grid_cos]) rfl
  · intro ht
    have h₁ := (link_cos s hu hv).2 ht
    have dm : 9334 < du a b := by
      exact_mod_cast (show ((9334:ℕ):ℝ) < du a b from lt _ (by decide) (by push_cast; linarith [wide_low]))
    have cl : C (du a b) ≤ C 9335 := cos_le_cos_of_nonneg_of_le_pi
      (by simpa using rad_le.mpr (by norm_num : (0:ℝ) ≤ 9335))
      (by simpa using rad_le.mpr dule)
      (rad_le.mpr (by exact_mod_cast (show 9335 ≤ du a b by omega)))
    exact bound_long (t := 0.2062) (by linarith [grid_cos.2.2]) le_rfl
end Mie.Star
