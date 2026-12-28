import Mie.Horizontal

/-! Oriented HCP labels. The origin changes by a translation on
horizontal steps and by point reflection on inclined steps. -/
noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie.Star
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def ren : I → I → I :=
  ![![0,1,2,3,4,5,6,7,8,9,10,11],
    ![0,1,2,3,4,5,9,10,11,6,7,8],
    ![1,0,5,4,3,2,6,8,7,9,11,10],
    ![1,0,5,4,3,2,9,11,10,6,8,7],
    ![3,2,1,0,5,4,7,6,8,10,9,11],
    ![3,2,1,0,5,4,10,9,11,7,6,8],
    ![2,3,4,5,0,1,7,8,6,10,11,9],
    ![2,3,4,5,0,1,10,11,9,7,8,6],
    ![4,5,0,1,2,3,8,6,7,11,9,10],
    ![4,5,0,1,2,3,11,9,10,8,6,7],
    ![5,4,3,2,1,0,8,7,6,11,10,9],
    ![5,4,3,2,1,0,11,10,9,8,7,6]]

def leftStep : I → I := ![1,0,3,2,5,4,0,2,4,0,2,4]
def rightStep : I → I := ![6,6,7,7,8,8,1,3,5,1,3,5]
def back : I → I := ![3,4,5,0,1,2,6,7,8,9,10,11]
def leftNew : I → I := ![2,5,4,1,0,3,7,8,6,10,11,9]
def rightNew : I → I := ![7,8,8,6,6,7,8,6,7,11,9,10]

lemma ren_code : ∀ t i j, D true (ren t i) (ren t j) = D true i j := by decide +kernel

lemma ren_surj : ∀ t i, ∃ j, ren t j = i := by decide +kernel

lemma tetra : ∀ i, D true i (leftStep i) = 9 ∧ D true i (rightStep i) = 9 ∧
    D true (leftStep i) (rightStep i) = 9 ∧ leftStep i < 6 ∧
    (rightStep i < 6 ↔ ¬i < 6) := by decide +kernel

lemma match_triple : ∀ i : I, ∀ a : I, (a < 6 ↔ i < 6) →
    ∀ b : I, (b < 6 ↔ i < 6) → D true a b = 9 →
    ∀ c : I, ¬ c < 6 → D true a c = 9 → D true b c = 9 →
    ∃ t, ren t (back i) = a ∧ ren t (leftNew i) = b ∧ ren t (rightNew i) = c := by
  decide +kernel

variable {F : Finset E} {p q : E}

def Fan.relabel (f : Fan F p) (h : f.h = true) (t : I) : Fan F p where
  h := true
  v := f.v ∘ ren t
  cover := by rw [Set.range_comp,show Set.range (ren t) = Set.univ from
                    Set.range_eq_univ.mpr (ren_surj t),Set.image_univ,f.cover]
  inj := f.inj.comp (fun {_ _} => (show ∀ t i j, ren t i = ren t j → i = j by decide +kernel) t _ _)
  radii := f.radii
  short := fun i j he => f.short _ _ (by rw [h,ren_code,he])
  long := fun i j he => f.long _ _ (by rw [h,ren_code]; exact he)

/-- A fan indexed with the HCP table. -/
structure Hex (F : Finset E) (p : E) extends Fan F p where
  hex : h = true

namespace Hex
variable (f : Hex F p) (i : I)

lemma flat (i : I) : Horizontal F p (f.v i) ↔ i < 6 := by
  simp only [f.toFan.horizontal,f.hex,true_and]

lemma step_edges (i : I) :
    Edge (f.v i) (f.v (leftStep i)) ∧ Edge (f.v i) (f.v (rightStep i)) ∧
      Edge (f.v (leftStep i)) (f.v (rightStep i)) := by
  obtain ⟨a,b,c,_⟩ := tetra i
  simp only [f.toFan.bond,f.hex,a,b,c,and_self]

lemma move_type (hp : p ∈ F) (g : Fan F (f.v i)) {j : I}
    (l : Fan F (f.v j)) (e : Edge (f.v i) (f.v j)) (h : i < 6 ∨ j < 6) :
    Horizontal F (f.v i) (f.v j) ↔ i < 6 ∧ j < 6 := by
  have a := f.radial i
  have b := f.radial j
  rcases h with hi|hj
  · rw [f.toFan.across g hp a.1 b.1 a.2 b.2 e ((f.flat i).mpr hi),f.flat]
    exact (and_iff_right hi).symm
  · rw [Horizontal.swap,f.toFan.across l hp b.1 a.1 b.2 a.2 e.symm ((f.flat j).mpr hj),f.flat]
    exact (and_iff_left hj).symm

def Joins (f : Hex F p) (i : I) (g : Hex F (f.v i)) : Prop :=
  g.v (back i) = p ∧ g.v (leftNew i) = f.v (leftStep i) ∧
    g.v (rightNew i) = f.v (rightStep i)

theorem continueAt {m n : ℝ} (H : Ground.L12) (s : Steep m n)
    (hp : p ∈ F) (hd : Clear n F p 17) :
    ∃ g : Hex F (f.v i), f.Joins i g := by
  have fan (j) : ∃ g : Fan F (f.v j), g.h = true :=
    (hd.restrict _ (r := 15) (by linarith [(f.radial j).2.2])).fan le_rfl H s (f.radial j).1
  obtain ⟨g,hg⟩ := fan i
  obtain ⟨u,hu,v,hl,w⟩ := tetra i
  obtain ⟨ij,ik,jk⟩ := f.step_edges i
  obtain ⟨a,ea⟩ := g.index hp (f.radial i).2.symm
  obtain ⟨b,eb⟩ := g.index (f.radial (leftStep i)).1 ij
  obtain ⟨c,ec⟩ := g.index (f.radial (rightStep i)).1 ik
  have flat (j : I) : g.h = true ∧ j < 6 ↔ j < 6 := and_iff_right hg
  have fa : a < 6 ↔ i < 6 := by
    rw [← flat a,← g.horizontal,ea,Horizontal.swap,f.flat]
  have fb : b < 6 ↔ i < 6 := by
    rw [← flat b,← g.horizontal,eb,f.move_type i hp g (fan _).choose ij (.inr hl)]
    exact and_iff_left hl
  have fc : ¬ c < 6 := by
    rw [← flat c,← g.horizontal,ec,f.move_type i hp g (fan _).choose ik
      (or_iff_not_imp_left.mpr w.mpr),w]
    exact fun t => t.2 t.1
  have code {j k} (h : Edge (g.v j) (g.v k)) : D true j k = 9 := hg ▸ g.bond.mp h
  obtain ⟨t,ta,tb,tc⟩ := match_triple i a fa b fb
    (code (by rw [ea,eb]; exact (f.radial _).2)) c fc
    (code (by rw [ea,ec]; exact (f.radial _).2)) (code (by rw [eb,ec]; exact jk))
  exact ⟨⟨g.relabel hg t,rfl⟩,(congrArg g.v ta).trans ea,
    (congrArg g.v tb).trans eb,(congrArg g.v tc).trans ec⟩
end Hex
end Mie.Star
