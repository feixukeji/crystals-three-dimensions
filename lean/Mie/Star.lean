import Mie.Graph
import Mie.Far

/-! Robust short-edge graph theorem in physical coordinates.
The second case in the gap has the full 25.26 δ allowance. -/
noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E)
open Ground.Star Finset
namespace Mie.Star
set_option maxHeartbeats 1200000

def direction (p y : E) := ‖y-p‖⁻¹ • (y-p)

variable {p y z : E}

lemma dir_unit (h : 0 < dist p y) : ‖direction p y‖ = 1 := by
  have t : 0 < ‖y-p‖ := by rwa [← dist_eq_norm_sub,dist_comm]
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr t),inv_mul_cancel₀ t.ne']

lemma projected (hy : 0 < dist p y) (hz : 0 < dist p z) :
    2 * (1-⟪direction p y,direction p z⟫) * (dist p y * dist p z) =
      dist y z ^ 2 - (dist p y-dist p z)^2 := by
  have k : dist y z ^ 2 = ‖y-p‖^2 + ‖z-p‖^2 - 2*⟪y-p,z-p⟫ := by
    rw [← dist_sub_right y z p,dist_eq_norm_sub,norm_sub_sq_real]
    ring
  rw [k,direction,direction,real_inner_smul_left,real_inner_smul_right,
    ← dist_eq_norm_sub,← dist_eq_norm_sub,dist_comm y p,dist_comm z p]
  field_simp
  ring

lemma projected_numeric {r s d t : ℝ} (hr : |r-1| ≤ 0.000001) (hs : |s-1| ≤ 0.000001)
    (e : 2*(1-t)*(r*s) = d^2 - (r-s)^2) :
    (|d-1| ≤ 0.000001 → Close t) ∧ (1.25997474 ≤ d → t ≤ 0.20624) := by
  obtain ⟨lr,ur⟩ := abs_le.mp hr
  obtain ⟨ls,us⟩ := abs_le.mp hs
  have rl : 0.999999 ≤ r := by linarith
  have sl : 0.999999 ≤ s := by linarith
  have rp : 0 < r := by linarith
  have sp : 0 < s := by linarith
  have pl := mul_le_mul rl sl (by norm_num) rp.le
  have pu := mul_le_mul (by linarith : r ≤ 1.000001) (by linarith : s ≤ 1.000001)
    sp.le (by norm_num)
  have hu : (r-s)^2 ≤ 0.000002^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
  have pos := mul_pos rp sp
  constructor
  · intro hd
    obtain ⟨l,u⟩ := abs_le.mp hd
    have lb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.999999)
      (by linarith : 0.999999 ≤ d) 2
    have ub := pow_le_pow_left₀ (by linarith : 0 ≤ d) (by linarith : d ≤ 1.000001) 2
    constructor <;> apply le_of_mul_le_mul_right _ pos <;>
      linarith only [pl,pu,hu,e,lb,ub,sq_nonneg (r-s)]
  · intro hd
    have lb := pow_le_pow_left₀ (by norm_num) hd 2
    apply le_of_mul_le_mul_right _ pos
    linarith only [lb,pu,hu,e]

def NearUnit (T : Finset E) (p : E) := ∀ y ∈ T, |dist p y-1| ≤ 0.000001
def Gapped (T : Finset E) := ∀ y ∈ T, ∀ z ∈ T, y ≠ z →
  |dist y z-1| ≤ 0.000001 ∨ 1.25997474 ≤ dist y z

variable {T : Finset E}

lemma NearUnit.pos (u : NearUnit T p) (hy : y ∈ T) : 0 < dist p y := by
  linarith [(abs_le.mp (u y hy)).1]

lemma projected_split (u : NearUnit T p) (g : Gapped T)
    (hy : y ∈ T) (hz : z ∈ T) (ne : y ≠ z) :
    Split ⟪direction p y,direction p z⟫ := by
  have t := projected_numeric (u y hy) (u z hz) (projected (u.pos hy) (u.pos hz))
  exact (g y hy z hz ne).imp t.1 t.2

lemma dir_inj (u : NearUnit T p) (g : Gapped T) : Set.InjOn (direction p) T := by
  intro y hy z hz e
  by_contra ne
  have h := projected_split u g hy hz ne
  rw [e,real_inner_self_eq_norm_sq,dir_unit (u.pos hz)] at h
  norm_num [Split,Close] at h

/-- D is the integer squared-distance table of the ideal stars in thirds.
The Boolean selects HCP (true) or FCC (false). -/
def Graph (T : Finset E) : Prop := ∃ (h : Bool) (v : I → E),
  Set.range v = (T : Set E) ∧ Function.Injective v ∧
  (∀ i j, D h i j = 9 → |dist (v i) (v j)-1| ≤ 0.000001) ∧
  (∀ i j, 9 < D h i j → 1.25997474 ≤ dist (v i) (v j))

theorem graph (u : NearUnit T p) (g : Gapped T) (hc : T.card = 12) : Graph T := by
  let A := T.image (direction p)
  have card : A.card = 12 := (card_image_of_injOn (dir_inj u g)).trans hc
  have un : Ground.Star.Unit A := by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact dir_unit (u.pos hy)
  have gap : GapOK A := by
    intro y hy z hz ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact projected_split u g ha hb (fun e => ne (by rw [e]))
  obtain ⟨h,w,r,app⟩ := fuzzy_grid card un gap
  have choose_pt (i) : ∃ y ∈ T, direction p y = w i :=
    mem_image.mp (show w i ∈ A from r.subset ⟨i,rfl⟩)
  choose v mem eq using choose_pt
  have rng : Set.range v = (T : Set E) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨i,rfl⟩; exact mem _
    · intro y hy
      obtain ⟨i,e⟩ := r.symm.subset (mem_image_of_mem (direction p) hy)
      exact ⟨i,dir_inj u g (mem i) hy ((eq i).trans e)⟩
  have inj : Function.Injective v := by
    rw [← Set.injOn_univ,← coe_univ,← card_image_iff]
    have e : univ.image v = T := coe_injective (by rw [coe_image,coe_univ,Set.image_univ,rng])
    simp [e,hc,I]
  have diag : ∀ a i, D a i i = 0 := by decide +kernel
  have step (i j) := projected_numeric (u _ (mem i)) (u _ (mem j))
    (projected (u.pos (mem i)) (u.pos (mem j)))
  refine ⟨h,v,rng,inj,?_,?_⟩
  · intro i j d
    have ne : i ≠ j := by rintro rfl; rw [diag] at d; contradiction
    apply (g _ (mem i) _ (mem j) (inj.ne ne)).resolve_right
    intro lo
    have ht := (step i j).2 lo
    rw [eq,eq] at ht
    linarith [(app.edge i j d).1]
  · intro i j d
    have ne : i ≠ j := by rintro rfl; rw [diag] at d; omega
    apply (g _ (mem i) _ (mem j) (inj.ne ne)).resolve_left
    intro lo
    have ht := (step i j).1 lo
    rw [eq,eq] at ht
    linarith [ht.1,app.far i j d]
end Mie.Star

namespace Mie
open Mie.Star
theorem Deep.graph {F : Finset E} {m n : ℝ} {p : E} (hd : Deep n F p 3)
    (H : Ground.L12) (s : Steep m n) (hp : p ∈ F) : Graph (first F p) := by
  have g := hd.self hp (by norm_num)
  apply Star.graph (p := p) _ _ g.1
  · exact fun y hy => (g.2 y hy).trans (delta_bounds s).2
  intro y hy z hz ne
  obtain ⟨⟨_,hm⟩,hu⟩ := first_mem.mp hy
  have h := hd.restrict y (r := 1.26) (by linarith)
  by_cases he : dist y z ≤ 1.03
  · left
    exact ((h.self hm (by norm_num)).2 z
      (first_mem.mpr ⟨⟨ne.symm,(first_mem.mp hz).1.2⟩,he⟩)).trans (delta_bounds s).2
  right
  linarith only [h.gap H s hm (first_mem.mp hz).1.2 (lt_of_not_ge he),(delta_bounds s).2]

end Mie
