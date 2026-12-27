import Ground.Trig

noncomputable section
open scoped RealInnerProductSpace Classical
open Real Finset
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1200000

lemma circle {u v : ℝ} (e : u^2+v^2=1) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 36000 ∧ C a = u ∧ S a = v := by
  have l : -1 ≤ u := by nlinarith [sq_nonneg v]
  have h : u ≤ 1 := by nlinarith [sq_nonneg v]
  let a := arccos u * 18000 / π
  have r : rad a = arccos u := by unfold a rad; field_simp
  have l' : 0 ≤ a := rad_le.mp (by rw [rad_zero,r]; exact arccos_nonneg u)
  have h' : a ≤ 18000 := rad_le.mp (by rw [rad_half,r]; exact arccos_le_pi u)
  have ca : C a = u := by rw [C,r,cos_arccos l h]
  have sa : S a = |v| := by
    rw [S,r,sin_arccos,show 1-u^2=v^2 by linarith,sqrt_sq_eq_abs]
  rcases le_or_gt 0 v with g|g
  · exact ⟨a,l',by linarith,ca,sa.trans (abs_of_nonneg g)⟩
  have t : a ≠ 0 := by
    intro z
    rw [z,S,rad_zero,sin_zero,abs_of_neg g] at sa
    linarith
  refine ⟨36000-a,by linarith,by linarith [lt_of_le_of_ne l' (Ne.symm t)],by rw [c_turn,ca],?_⟩
  rw [S,rad_sub,rad_full,sin_two_pi_sub,← S,sa,abs_of_neg g,neg_neg]

def lat (z : ℝ) := arccos (-z)*18000/π
lemma lat_rad (z) : rad (lat z) = arccos (-z) := by unfold lat rad; field_simp

lemma param (w : E) (e : ‖w‖ = 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 36000 ∧
    w 0 = S (lat (w 2))*C a ∧ w 1 = S (lat (w 2))*S a ∧ w 2 = -C (lat (w 2)) := by
  have m : w 0 ^ 2+w 1 ^ 2+w 2 ^ 2 = 1 := by
    have g := EuclideanSpace.norm_sq_eq w
    rw [e] at g
    simp [Fin.sum_univ_succ] at g
    linarith
  have h : 0 ≤ 1-(-w 2)^2 := by nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]
  have z : w 2 = -C (lat (w 2)) := by
    rw [C,lat_rad,cos_arccos (by nlinarith) (by nlinarith),neg_neg]
  have j : S (lat (w 2))^2 = w 0^2+w 1^2 := by
    rw [S,lat_rad,sin_arccos,sq_sqrt h]; linarith
  by_cases n : S (lat (w 2)) = 0
  · refine ⟨0,le_rfl,by norm_num,?_,?_,z⟩ <;> rw [n,zero_mul] <;> rw [n] at j <;>
      nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]
  obtain ⟨a,l,r,ca,sa⟩ := circle (u := w 0/S (lat (w 2))) (v := w 1/S (lat (w 2)))
    (by rw [div_pow,div_pow,← add_div,← j,div_self (pow_ne_zero _ n)])
  exact ⟨a,l,r,by rw [ca,mul_div_cancel₀ _ n],by rw [sa,mul_div_cancel₀ _ n],z⟩

def sph (a b t : ℝ) := C a*C b+S a*S b*C t
def north : E := !₂[0,0,1]
structure Polar (V : Finset E) (p : E) (x y : E → ℝ) : Prop where
  low : ∀ v ∈ V, 0 ≤ x v
  top : ∀ v ∈ V, x v ≤ 18000
  west : ∀ v ∈ V, 0 ≤ y v
  east : ∀ v ∈ V, y v < 36000
  level : ∀ v ∈ V, ⟪p,v⟫ = -C (x v)
  dot : ∀ v ∈ V, ∀ w ∈ V, ⟪v,w⟫ = sph (x v) (x w) (y v-y w)

lemma polarize {V : Finset E} {p : E} (un : Unit V) (hp : p ∈ V) :
    ∃ x y, Polar V p x y := by
  have n : ‖p‖ = ‖north‖ := by
    rw [un _ hp]
    have h := EuclideanSpace.norm_sq_eq north
    rw [show ‖north‖^2 = 1 by rw [h]; simp [north,Fin.sum_univ_succ]] at h
    exact (sq_eq_sq₀ (by norm_num) (norm_nonneg _)).mp (by rw [EuclideanSpace.norm_sq_eq]; simp [north,Fin.sum_univ_succ])
  let Q : Rotation := (ℝ ∙ (p-north))ᗮ.reflection
  have e : Q p = north := Submodule.reflection_sub n
  choose! y hy using fun v hv => param (Q v) ((Q.norm_map v).trans (un v hv))
  refine ⟨fun v => lat (Q v 2),y,?_,?_,fun v hv => (hy _ hv).1,fun v hv => (hy _ hv).2.1,?_,?_⟩
  · intro v hv
    apply rad_le.mp
    rw [rad_zero,lat_rad]
    exact arccos_nonneg _
  · intro v hv
    apply rad_le.mp
    rw [rad_half,lat_rad]
    exact arccos_le_pi _
  · intro v hv
    rw [← Q.inner_map_map p v,e,Star.dot]
    simpa [north,Fin.sum_univ_succ] using (hy v hv).2.2.2.2
  · intro v hv w hw
    rw [← Q.inner_map_map v w,Star.dot,sph,show C (y v-y w) = cos (rad (y v-y w)) from rfl,rad_sub,cos_sub]
    simp only [Fin.sum_univ_succ]
    obtain ⟨_,_,a,b,c⟩ := hy _ hv
    obtain ⟨_,_,d,f,g⟩ := hy _ hw
    change Q v 0 * Q w 0 + (Q v 1 * Q w 1 + (Q v 2 * Q w 2 + 0)) = _
    rw [a,b,d,f,show Q v 2 * Q w 2 = (-C (lat (Q v 2)))*(-C (lat (Q w 2))) from congrArg₂ (· * ·) c g]
    unfold C S
    ring

def Sector (x : ℝ) : Prop := (7052.87 ≤ x ∧ x ≤ 7052.88) ∨ 9334 ≤ x

lemma Sector.min {x : ℝ} (s : Sector x) : 7052.87 ≤ x := by
  rcases s with h|h
  · exact h.1
  · linarith

namespace Polar
variable {V : Finset E} {p : E} {x y : E → ℝ} (s : Polar V p x y)
include s
lemma contact {u} (hu : u ∈ links V p) : x u = 12000 := by
  obtain ⟨hv,e⟩ := mem_filter.mp hu
  rw [s.level _ hv] at e
  have a : C 12000 = -1/2 := by
    rw [C,show rad 12000 = π-π/3 by unfold rad; ring,cos_pi_sub,cos_pi_div_three]; ring
  rcases lt_trichotomy (x u) 12000 with h|h|h
  · linarith [c_cos (s.low _ hv) (by norm_num) h]
  · exact h
  · linarith [c_cos (by norm_num) (s.top _ hv) h]
lemma other {u} (hu : u ∈ V) (e : ⟪p,u⟫ ≤ 0.2062) : x u ≤ 10200 := by
  rw [s.level _ hu] at e
  have a : C 10200 = - C 7800 := by
    rw [C,C,show rad 10200 = π-rad 7800 by unfold rad; ring,cos_pi_sub]
  by_contra! h
  linarith [c_cos (by norm_num) (s.top _ hu) h,c_far]
lemma link_dot {u v} (hu : u ∈ links V p) (hv : v ∈ links V p) :
    ⟪u,v⟫ = (1+3*C (y u-y v))/4 := by
  rw [s.dot _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1,s.contact hu,s.contact hv,sph]
  have a : C 12000 = -1/2 := by
    rw [C,show rad 12000 = π-π/3 by unfold rad; ring,cos_pi_sub,cos_pi_div_three]; ring
  have b : S 12000 * S 12000 = 3/4 := by
    have h := cos_sq_add_sin_sq (rad 12000)
    unfold S; unfold C at a
    rw [a] at h; linarith
  rw [a,b]
  ring

lemma gap_pair (g : Gap V) {u v} (hu : u ∈ links V p) (hv : v ∈ links V p)
    (e : u ≠ v) (l : y u ≤ y v) : Sector (y v-y u) ∧ Sector (36000 - (y v-y u)) := by
  have m := g _ (mem_filter.mp hv).1 _ (mem_filter.mp hu).1 (Ne.symm e)
  rw [s.link_dot hv hu] at m
  have cl : C (y v-y u) = 1/3 ∨ C (y v-y u) ≤ (4*0.2062-1)/3 := by
    rcases m with m|m
    · left; linarith
    · right; linarith
  have b := s.west _ (mem_filter.mp hu).1
  have a := s.east _ (mem_filter.mp hv).1
  by_cases t : y v-y u ≤ 18000
  · exact ⟨sector (by linarith) t cl,Or.inr (by linarith)⟩
  · exact ⟨Or.inr (by linarith),sector (by linarith) (by linarith) (by rw [c_turn]; exact cl)⟩

lemma sorted (g : Gap V) {n : ℕ} (c : n ≤ (links V p).card) :
    ∃ z : Fin n → ℝ, StrictMono z ∧ ∀ i, ∃ v ∈ links V p, y v = z i := by
  have inj : Set.InjOn y (links V p) := by
    intro u hu v hv e
    by_contra ne
    linarith [(s.gap_pair g hu hv ne e.le).1.min]
  have h : n ≤ ((links V p).image y).card := by rw [card_image_of_injOn inj]; exact c
  obtain ⟨t,sub,ct⟩ := exists_subset_card_eq h
  exact ⟨t.orderEmbOfFin ct,(t.orderEmbOfFin ct).strictMono,
    fun i => mem_image.mp (sub (t.orderEmbOfFin_mem ct i))⟩
end Polar
end Ground.Star
