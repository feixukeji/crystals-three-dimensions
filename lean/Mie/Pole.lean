import Ground.Polar

/-! Perturbed version of the moment argument in Ground.Moment. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Ground (E)
open Ground.Star Finset Real
namespace Mie.Star
set_option maxHeartbeats 800000

def Close (z : ℝ) := 0.499997 ≤ z ∧ z ≤ 0.500003
def Split (z : ℝ) := Close z ∨ z ≤ 0.20624
def GapOK (V : Finset E) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Split ⟪u,v⟫
def adj (V : Finset E) (p : E) := V.filter fun v => Close ⟪p,v⟫
def poly (z : ℝ) := (z+2/3)^2*(z-0.20624)

variable {V : Finset E} {p : E} {x y : E → ℝ}

theorem pole_exists (un : Ground.Star.Unit V) (card : V.card = 12) (g : GapOK V) :
    ∃ u ∈ V, 4 ≤ (adj V u).card := by
  by_contra! H
  have upper (u) (hu : u ∈ V) :
      ∑ v ∈ V, poly ⟪u,v⟫ ≤ poly 1 + 3*poly 0.500003 := by
    have d : (adj V u).card ≤ 3 := Nat.le_of_lt_succ (H _ hu)
    calc
      _ ≤ ∑ v ∈ V, ((if v=u then poly 1 else 0) +
          (if Close ⟪u,v⟫ then poly 0.500003 else 0)) := by
        apply sum_le_sum
        intro v hv
        by_cases e : v = u
        · subst v
          norm_num [real_inner_self_eq_norm_sq,un u hu,Close]
        rw [ite_eq_right e,zero_add]
        split
        · next h =>
            unfold poly
            exact mul_le_mul (pow_le_pow_left₀ (by linarith [h.1])
              (add_le_add h.2 le_rfl) _) (sub_le_sub h.2 le_rfl) (by linarith [h.1])
              (sq_nonneg _)
        · next h =>
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
              (sub_nonpos.mpr ((g u hu v hv (Ne.symm e)).resolve_left h))
      _ = poly 1 + ((adj V u).card:ℝ)*poly 0.500003 := by
        rw [sum_add_distrib,sum_ite_eq',ite_eq_left hu,← sum_filter,sum_const,nsmul_eq_mul]
        rfl
      _ ≤ _ := by
        have : ((adj V u).card:ℝ) ≤ 3 := by exact_mod_cast d
        unfold poly; linarith
  have h := sum_le_sum upper
  have expand (t : ℝ) : poly t =
      t^3 + (4/3-0.20624)*t^2 + (4/9-4/3*0.20624)*t^1 - 4/9*0.20624 := by
    unfold poly; ring
  simp_rw [expand,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card,nsmul_eq_mul] at h
  push_cast at h
  linarith [moment V 1,second V un card,moment V 3]

def SectorOK (x : ℝ) : Prop := (7052.80 ≤ x ∧ x ≤ 7052.95) ∨ 9334 ≤ x

lemma SectorOK.min {x : ℝ} (h : SectorOK x) : 7052.80 ≤ x := by
  rcases h with u|u
  · exact u.1
  · linarith

lemma narrow_low : 0.333346 < C 7052.80 := by
  have e := approx_bound 7052800 (by decide) (by decide)
  rw [show approx 7052800 = 33334615 by decide +kernel,abs_le] at e
  norm_num at e
  rw [show (7052.80:ℝ) = 7052800/1000 by norm_num]
  linarith

lemma narrow_high : C 7052.95 < 0.333322 := by
  have e := approx_bound 7052950 (by decide) (by decide)
  rw [show approx 7052950 = 33332147 by decide +kernel,abs_le] at e
  norm_num at e
  rw [show (7052.95:ℝ) = 7052950/1000 by norm_num]
  linarith

lemma wide_low : -0.0583 < C 9334 := by
  have e := approx_bound 8666000 (by decide) (by decide)
  rw [show approx 8666000 = 5826098 by decide +kernel,abs_le] at e
  norm_num at e
  rw [C,show rad 9334 = π-rad 8666 by unfold rad; ring,cos_pi_sub]
  change _ < -C 8666
  linarith

lemma other_pos (s : Polar V p x y) {u} (hu : u ∈ V) (h : ⟪p,u⟫ ≤ 0.20624) :
    x u ≤ 10200 := by
  have e := approx_bound 7800000 (by decide) (by decide)
  rw [show approx 7800000 = 20791169 by decide +kernel,abs_le] at e
  norm_num at e
  have k : 0.20624 < C 7800 := by linarith
  have a : C 10200 = - C 7800 := by
    rw [C,C,show rad 10200 = π-rad 7800 by unfold rad; ring,cos_pi_sub]
  rw [s.level _ hu] at h
  by_contra! hu'
  linarith [c_cos (by norm_num) (s.top _ hu) hu']

lemma latitude (s : Polar V p x y) {u} (hu : u ∈ adj V p) :
    -0.500003 ≤ C (x u) ∧ C (x u) ≤ -0.499997 ∧ 0.86602 ≤ S (x u) ∧ S (x u) ≤ 0.86603 ∧
    0.749996 ≤ S (x u)^2 ∧ S (x u)^2 ≤ 0.750004 := by
  obtain ⟨hm,h⟩ := mem_filter.mp hu
  rw [s.level _ hm] at h
  have hp : 0 ≤ S (x u) := sin_nonneg_of_nonneg_of_le_pi
    (by simpa using rad_le.mpr (s.low u hm)) (by simpa using rad_le.mpr (s.top u hm))
  have e : C (x u)^2 + S (x u)^2 = 1 := cos_sq_add_sin_sq _
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.499997) h.1 2
  have hd := pow_le_pow_left₀ (by linarith [h.1] : 0 ≤ -C (x u)) h.2 2
  refine ⟨by linarith [h.2], by linarith [h.1], ?_,?_,?_,?_⟩ <;> nlinarith

lemma link_cos (s : Polar V p x y) {u v} (hu : u ∈ adj V p) (hv : v ∈ adj V p) :
    (Close ⟪u,v⟫ → 0.333322 ≤ C (y u-y v) ∧ C (y u-y v) ≤ 0.333346) ∧
    (⟪u,v⟫ ≤ 0.20624 → C (y u-y v) ≤ -0.0583) := by
  obtain ⟨a,b,c,_,l,r⟩ := latitude s hu
  obtain ⟨d,e,f,_,j,k⟩ := latitude s hv
  have hc : 0.2499969 ≤ C (x u)*C (x v) ∧ C (x u)*C (x v) ≤ 0.2500031 := by
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr e),
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d)]
  have hs : 0.749996 ≤ S (x u)*S (x v) ∧ S (x u)*S (x v) ≤ 0.750004 := by
    rcases le_total (S (x u)) (S (x v)) with h|h <;> constructor <;> nlinarith
  have h := s.dot u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
  rw [sph] at h
  have t : 0 < S (x u)*S (x v) := by linarith
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · apply le_of_mul_le_mul_left _ t; linarith
    · apply le_of_mul_le_mul_left _ t; linarith
  · intro h₁
    apply le_of_mul_le_mul_left _ t; linarith
end Mie.Star
