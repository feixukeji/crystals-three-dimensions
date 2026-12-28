import Mie.Star
import Mie.Incidence

noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
set_option maxHeartbeats 900000
def Edge (p q : E) := p ≠ q ∧ dist p q ≤ 1.03
def Diag (p q : E) := 1.25 ≤ dist p q ∧ dist p q ≤ 1.55

lemma Edge.symm {p q : E} (h : Edge p q) : Edge q p := ⟨h.1.symm,by rw [dist_comm]; exact h.2⟩
lemma Diag.symm {p q : E} (h : Diag p q) : Diag q p := by unfold Diag; rw [dist_comm]; exact h
lemma edge_first {F : Finset E} {p q : E} (hq : q ∈ F) :
    q ∈ first F p ↔ Edge p q := by
  simp [first_mem,hq,Edge,ne_comm]

namespace Star
structure Fan (F : Finset E) (p : E) where
  h : Bool
  v : I → E
  cover : Set.range v = (first F p : Set E)
  inj : Function.Injective v
  radii : NearUnit (first F p) p
  short : ∀ i j, D h i j = 9 → |dist (v i) (v j)-1| ≤ 0.000001
  long : ∀ i j, 9 < D h i j → 1.25997474 ≤ dist (v i) (v j)

variable {F : Finset E} {p : E}
namespace Fan
variable (f : Fan F p) {i j : I}

lemma member (i : I) : f.v i ∈ first F p := f.cover.subset ⟨i,rfl⟩
lemma get {y : E} (hy : y ∈ first F p) : ∃ i, f.v i = y := f.cover.symm.subset hy
lemma radius (i : I) : |dist p (f.v i)-1| ≤ 0.000001 := f.radii _ (f.member i)
lemma pos (i : I) : 0 < dist p (f.v i) := f.radii.pos (f.member i)

lemma bond : Edge (f.v i) (f.v j) ↔ D f.h i j = 9 := by
  constructor
  · intro he
    exact (distinct f.h i j (fun e => he.1 (by rw [e]))).resolve_right
      (fun h => by linarith [f.long i j h,he.2])
  · intro hd
    refine ⟨f.inj.ne (by rintro rfl; rw [diag_zero] at hd; contradiction),?_⟩
    linarith [(abs_le.mp (f.short i j hd)).2]

def dir (i : I) := direction p (f.v i)
def dirs (_f : Fan F p) := (first F p).image (direction p)

lemma unit (i : I) : ‖f.dir i‖ = 1 := dir_unit (f.pos i)
lemma dmem (i : I) : f.dir i ∈ f.dirs := mem_image_of_mem _ (f.member i)

lemma dshort (he : D f.h i j = 9) : Close ⟪f.dir i,f.dir j⟫ :=
  (projected_numeric (f.radius i) (f.radius j) (projected (f.pos i) (f.pos j))).1 (f.short i j he)

lemma dlong (he : 9 < D f.h i j) : ⟪f.dir i,f.dir j⟫ ≤ 0.20624 :=
  (projected_numeric (f.radius i) (f.radius j) (projected (f.pos i) (f.pos j))).2 (f.long i j he)

lemma un : Ground.Star.Unit f.dirs := by
  intro v hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact dir_unit (f.radii.pos hy)

lemma gap : GapOK f.dirs := by
  intro y hy z hz ne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  obtain ⟨i,rfl⟩ := f.get ha
  obtain ⟨j,rfl⟩ := f.get hb
  exact (distinct f.h i j (fun he => ne (by rw [he]))).imp (f.dshort) (f.dlong)

lemma dir_injective : Function.Injective f.dir := by
  intro i j e
  by_contra ne
  have u : ⟪f.dir i,f.dir j⟫ = 1 := by rw [e,real_inner_self_eq_norm_sq,f.unit,one_pow]
  rcases distinct f.h i j ne with h|h
  · linarith [(f.dshort h).2]
  · linarith [f.dlong h]

lemma dot_low (h : D f.h i j = 18) : -0.18 ≤ ⟪f.dir i,f.dir j⟫ := by
  obtain ⟨a,b,ab,ia,ib,ja,jb⟩ := complement _ _ _ h
  have u (k) : ⟪f.dir k,f.dir k⟫ = 1 := by rw [real_inner_self_eq_norm_sq,f.unit,one_pow]
  have t := real_inner_self_nonneg (x := (f.dir i + f.dir j) - (0.8:ℝ) • (f.dir a + f.dir b))
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (f.dir i) (f.dir j),
    real_inner_comm (f.dir i) (f.dir a),real_inner_comm (f.dir i) (f.dir b),
    real_inner_comm (f.dir j) (f.dir a),real_inner_comm (f.dir j) (f.dir b),
    real_inner_comm (f.dir a) (f.dir b),u] at t
  have h₂ : 9 < D f.h a b := by omega
  linarith only [t,(f.dshort ia).1,(f.dshort ib).1,(f.dshort ja).1,(f.dshort jb).1,f.dlong h₂]

lemma diagonal (h : D f.h i j = 18) : Diag (f.v i) (f.v j) := by
  have hi := abs_le.mp (f.radius i)
  have hj := abs_le.mp (f.radius j)
  have e := projected (f.pos i) (f.pos j)
  change 2 * (1-⟪f.dir i,f.dir j⟫) * _ = _ at e
  have a := mul_le_mul_of_nonneg_right (sub_le_sub (le_refl 1) (f.dot_low h))
    (mul_pos (f.pos i) (f.pos j)).le
  have b := mul_le_mul (by linarith : dist p (f.v i) ≤ 1.000001)
    (by linarith : dist p (f.v j) ≤ 1.000001) dist_nonneg (by norm_num)
  have d : (dist p (f.v i)-dist p (f.v j))^2 ≤ (0.000002:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
  exact ⟨by linarith [f.long i j (by omega)],by nlinarith only [e,a,b,d]⟩

end Fan
end Star
open Mie.Star

lemma Deep.fan {F : Finset E} {m n : ℝ} {p : E} (hd : Deep n F p 3)
    (H : Ground.L12) (s : Steep m n) (hp : p ∈ F) : Nonempty (Fan F p) := by
  obtain ⟨h,v,hv,inj,he,hl⟩ := hd.graph H s hp
  exact ⟨h,v,hv,inj,fun _ hy => ((hd.self hp (by norm_num)).2 _ hy).trans (delta_bounds s).2,he,hl⟩
end Mie
