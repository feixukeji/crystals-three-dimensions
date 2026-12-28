import Mie.Advantage

/-! The number of tetrahedra on a triangle detects the two horizontal
steps in the link of a horizontal edge. The test uses only the physical
graph, so the two endpoint charts give identical answers. -/
noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def degreeOn (F : Finset E) (p q r : E) :=
  (commonSites F p q ∩ first F r).card

def Horizontal (F : Finset E) (p q : E) : Prop :=
  ∃ r ∈ commonSites F p q, degreeOn F p q r ≠ 1

variable {F : Finset E} {p q r : E} {i j : I}

lemma Horizontal.swap : Horizontal F p q ↔ Horizontal F q p := by
  simp only [Horizontal,degreeOn,commonSites,inter_comm (first F p) (first F q)]

lemma degreeOn.rotate (F : Finset E) (p q r : E) :
    degreeOn F p q r = degreeOn F q r p := by
  rw [degreeOn,degreeOn,commonSites,commonSites,inter_assoc,inter_comm]

namespace Star.Fan

def linkSize (h : Bool) (i j : I) :=
  (univ.filter fun k => D h i k = 9 ∧ D h j k = 9).card

lemma link_table : ∀ h i j, D h i j = 9 →
    (linkSize h i j ≠ 1 ↔ h = true ∧ i < 6 ∧ j < 6) := by decide +kernel

lemma link_witness : ∀ i : I, i < 6 → ∃ j : I, j < 6 ∧ D true i j = 9 := by decide +kernel

variable (f : Fan F p)

lemma triangle_size (i j : I) : degreeOn F p (f.v i) (f.v j) = linkSize f.h i j := by
  have eq : commonSites F p (f.v i) ∩ first F (f.v j) =
      (univ.filter fun k => D f.h i k = 9 ∧ D f.h j k = 9).image f.v := by
    ext z
    simp only [mem_inter,in_common,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨hm,hp,hi⟩,hj⟩
      obtain ⟨k,rfl⟩ := f.index hm hp
      exact ⟨k,⟨f.bond.mp hi,f.bond.mp ((edge_first hm).mp hj)⟩,rfl⟩
    · rintro ⟨k,⟨hi,hj⟩,rfl⟩
      exact ⟨⟨(f.radial k).1,(f.radial k).2,f.bond.mpr hi⟩,
        (edge_first (f.radial k).1).mpr (f.bond.mpr hj)⟩
  rw [degreeOn,eq,card_image_of_injective _ f.inj,linkSize]

theorem horizontal (i : I) : Horizontal F p (f.v i) ↔ f.h = true ∧ i < 6 := by
  constructor
  · rintro ⟨z,hz,hd⟩
    obtain ⟨hm,hp,hi⟩ := in_common.mp hz
    obtain ⟨j,rfl⟩ := f.index hm hp
    rw [f.triangle_size,link_table _ _ _ (f.bond.mp hi)] at hd
    exact ⟨hd.1,hd.2.1⟩
  · rintro ⟨hh,hi⟩
    obtain ⟨j,hj,e⟩ := link_witness i hi
    rw [← hh] at e
    refine ⟨_,in_common.mpr ⟨(f.radial j).1,(f.radial j).2,f.bond.mpr e⟩,?_⟩
    rw [f.triangle_size,link_table _ _ _ e]
    exact ⟨hh,hi,hj⟩

include f
theorem horizontal_triangle (hq : q ∈ F) (hr : r ∈ F)
    (pq : Edge p q) (pr : Edge p r) (qr : Edge q r) :
    degreeOn F p q r ≠ 1 ↔ Horizontal F p q ∧ Horizontal F p r := by
  obtain ⟨i,rfl⟩ := f.index hq pq
  obtain ⟨j,rfl⟩ := f.index hr pr
  rw [f.triangle_size,link_table _ _ _ (f.bond.mp qr),f.horizontal,f.horizontal]
  tauto

/-- Propagation around a triangle having one horizontal edge. -/
theorem across (g : Fan F q) (hp : p ∈ F) (hq : q ∈ F) (hr : r ∈ F)
    (pq : Edge p q) (pr : Edge p r) (qr : Edge q r) (hh : Horizontal F p q) :
    Horizontal F q r ↔ Horizontal F p r := by
  have u := f.horizontal_triangle hq hr pq pr qr
  have v := g.horizontal_triangle hr hp qr pq.symm pr.symm
  rw [degreeOn.rotate] at u
  simp only [hh,true_and] at u
  rw [Horizontal.swap (p := q) (q := p)] at v
  simp only [hh,and_true] at v
  exact v.symm.trans u

end Star.Fan

/-- Distance from every bad root and every counted cubic root. -/
def Clear (n : ℝ) (F : Finset E) (p : E) (R : ℝ) :=
  Deep n F p R ∧ ∀ q ∈ around F p R, cubic n F q = 0

variable {m n R : ℝ}
lemma Clear.restrict (hd : Clear n F p R) (q : E) {r : ℝ} (h : dist p q + r ≤ R) :
    Clear n F q r := by
  refine ⟨hd.1.restrict _ h,fun y hy => hd.2 _ ?_⟩
  obtain ⟨hm,hu⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hm,by linarith [dist_triangle p q y]⟩

lemma Clear.hcp (hd : Clear n F p R) (hR : 15 ≤ R) (hp : p ∈ F) (f : Star.Fan F p) :
    f.h = true := by
  apply Bool.eq_true_of_not_eq_false
  intro e
  have h := hd.2 p (mem_filter.mpr ⟨hp,by rw [dist_self]; linarith⟩)
  have h' : Deep n F p 15 ∧ ∃ g : Star.Fan F p, g.h = false :=
    ⟨hd.1.restrict _ (by simpa),f,e⟩
  simp [cubic,h'] at h

lemma Clear.fan (hd : Clear n F p R) (hR : 15 ≤ R) (H : Ground.L12) (s : Steep m n)
    (hp : p ∈ F) : ∃ f : Star.Fan F p, f.h = true := by
  obtain ⟨f⟩ := (hd.1.restrict p (r := 3) (by rw [dist_self]; linarith)).fan H s hp
  exact ⟨f,hd.hcp hR hp f⟩
end Mie
