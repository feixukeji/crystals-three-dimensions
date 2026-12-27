import Ground.Stars

/-! Intrinsic recognition of the six equatorial directions at an HCP star. -/
noncomputable section
open scoped Classical
namespace Ground
set_option linter.all false
set_option maxHeartbeats 1000000

/-- A contact edge whose endpoints have two common neighbours at squared
distance 8/3. The definition is independent of any choice of chart. -/
def Marked (X : Set E) (x u : E) : Prop :=
  u ∈ Contacts X x ∧ ∃ a ∈ Contacts X x, ∃ b ∈ Contacts X x,
    ‖a-u‖ = 1 ∧ ‖b-u‖ = 1 ∧ ‖a-b‖^2 = 8/3

namespace Hexagon
open Finset

-- Integer numerators in the first two primitive coordinates, denominator 3.
def ring6 : Finset Idx :=
  {(3,0,0), (0,3,0), (-3,3,0), (-3,0,0), (0,-3,0), (3,-3,0)}
def star12 : Finset Idx :=
  ring6 ∪ {(0,0,1), (-3,0,1), (0,-3,1), (2,2,-1), (-1,2,-1), (2,-1,-1)}
def point (i : Idx) : E := vec (i.1/3) (i.2.1/3) i.2.2
def numerator (i : Idx) : ℤ := q (i.1,i.2.1,3*i.2.2)

lemma encode (v : E) : v ∈ HCPStar ↔ ∃ i ∈ star12, v = point i := by
  norm_num [HCPStar,star12,ring6,point,or_assoc,or_and_right,exists_or,
    show (-3:ℝ)/3 = -1 by norm_num]
  simp only [or_left_comm, or_comm, or_assoc]

lemma point_sub (i j : Idx) : point (i-j) = point i - point j := by
  simp [point,vec_sub,sub_div]

lemma point_neg (i : Idx) : point (-i) = -point i := by
  simpa [show point 0 = 0 by simp [point]] using point_sub 0 i

lemma point_sq (i : Idx) : 9*‖point i‖^2 = numerator i := by
  simp [point,numerator,q,vec_sq]
  ring

lemma point_inj : Function.Injective point := by
  intro i j h
  have hn := point_sq (i-j)
  rw [point_sub,h,sub_self,norm_zero] at hn
  have he : (i-j).1 = 0 ∧ (i-j).2.1 = 0 ∧ (i-j).2.2 = 0 := by
    have zero : ((i-j).1,(i-j).2.1,3*(i-j).2.2) = (0 : Idx) := by
      by_contra ne
      have hl : (1:ℝ) ≤ numerator (i-j) := by exact_mod_cast q_pos _ ne
      linarith
    simpa using zero
  exact sub_eq_zero.mp (Prod.ext he.1 (Prod.ext he.2.1 he.2.2))

lemma unit_iff (i : Idx) : ‖point i‖ = 1 ↔ numerator i = 9 := by
  have h := point_sq i
  constructor
  · intro e
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [e] at h
    linarith
  · intro e
    rw [e] at h
    norm_num at h
    exact h.resolve_right (by have := norm_nonneg (point i); linarith)

lemma pair_iff (i : Idx) : ‖point i‖^2 = 8/3 ↔ numerator i = 24 := by
  have h := point_sq i
  constructor
  · intro e
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith
  · intro e
    rw [e] at h
    norm_num at h
    linarith

set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

lemma recognize : ∀ a ∈ star12, ∀ b ∈ star12, numerator (a-b) = 24 →
    ∀ u ∈ star12, numerator (a-u) = 9 → numerator (b-u) = 9 → u ∈ ring6 := by
  decide +kernel

lemma witnesses : ∀ u ∈ ring6, u ∈ star12 ∧ -u ∈ ring6 ∧
    ∃ a ∈ star12, ∃ b ∈ star12,
      numerator (a-u) = 9 ∧ numerator (b-u) = 9 ∧ numerator (a-b) = 24 := by
  decide +kernel

lemma split_table : ∀ u ∈ ring6, ∀ v ∈ star12, u-v ∈ star12 → v ∈ ring6 := by
  decide +kernel

variable {X : Set E} {x u v : E} {Q : Rotation}

lemma contacts (h : Contacts X x = Q '' HCPStar) :
    u ∈ Contacts X x ↔ ∃ i ∈ star12, u = Q (point i) := by
  rw [h]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (encode a).mp ha
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,(encode _).mpr ⟨i,hi,rfl⟩,rfl⟩

lemma marked (h : Contacts X x = Q '' HCPStar) :
    Marked X x u ↔ ∃ i ∈ ring6, u = Q (point i) := by
  constructor
  · rintro ⟨hu,a,ha,b,hb,da,db,d⟩
    obtain ⟨i,hi,rfl⟩ := (contacts h).mp hu
    obtain ⟨j,hj,rfl⟩ := (contacts h).mp ha
    obtain ⟨k,hk,rfl⟩ := (contacts h).mp hb
    simp only [← map_sub,Q.norm_map,← point_sub,unit_iff,pair_iff] at da db d
    exact ⟨i,recognize j hj k hk d i hi da db,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨h₀,_,a,ha,b,hb,da,db,d⟩ := witnesses i hi
    refine ⟨(contacts h).mpr ⟨_,h₀,rfl⟩,_,(contacts h).mpr ⟨_,ha,rfl⟩,
      _,(contacts h).mpr ⟨_,hb,rfl⟩,?_⟩
    simp only [← map_sub,Q.norm_map,← point_sub,unit_iff,pair_iff]
    exact ⟨da,db,d⟩

lemma no_cubic (h : Contacts X x = Q '' FCCStar) (m : Marked X x u) : False := by
  obtain ⟨_,a,ha,b,hb,_,_,d⟩ := m
  rw [h] at ha hb
  obtain ⟨y,hy,rfl⟩ := ha
  obtain ⟨z,hz,rfl⟩ := hb
  obtain ⟨i,hi⟩ := Λ_sub hy.1 hz.1
  rw [← map_sub,Q.norm_map,← hi,site_sq] at d
  have e : 3*q i = 8 := by
    exact_mod_cast (show 3*(q i : ℝ) = 8 by linarith)
  omega

lemma closed (h : Contacts X x = Q '' HCPStar) (m : Marked X x u) :
    Marked X x (-u) ∧
    ∀ v ∈ Contacts X x, u-v ∈ Contacts X x → Marked X x v := by
  obtain ⟨i,hi,rfl⟩ := (marked h).mp m
  refine ⟨(marked h).mpr ⟨-i,(witnesses i hi).2.1,by rw [point_neg,map_neg]⟩,?_⟩
  intro v hv hw
  obtain ⟨j,hj,rfl⟩ := (contacts h).mp hv
  obtain ⟨k,hk,e⟩ := (contacts h).mp hw
  rw [← map_sub,← point_sub] at e
  have eq := point_inj (Q.injective e)
  exact (marked h).mpr ⟨j,split_table i hi j hj (eq.symm ▸ hk),rfl⟩

end Hexagon
end Ground
