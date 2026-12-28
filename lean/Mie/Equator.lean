import Mie.Tangent

/-! In a twelve-point star, the diagonals come in six squares.
An edge in the link occurs in two squares minus the number of
tetrahedra on the triangle through the root. -/
noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
open Star.Fan
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def linkWeight (F : Finset E) (p i k : E) := 2-(degreeOn F p i k : ℝ)
def deviation (Z : ℝ) (i k : E) := dist i k^2-Z/2
def equator (F : Finset E) (p : E) (Z : ℝ) :=
  ∑ i ∈ first F p, ∑ k ∈ first F p,
    if Edge i k then linkWeight F p i k * deviation Z i k else 0

namespace Star.Fan
def corners (h : Bool) (i j : I) := univ.filter fun k => D h i k = 9 ∧ D h j k = 9

private def partner (h : Bool) (i j : I) : I × I :=
  if i < 6 then
    if j < 9 then
      (![5,2,1,4,3,0,0,0,0,0,0,0] i, ![6,6,7,7,8,8,0,0,0,0,0,0] i)
    else if h then
      (![5,2,1,4,3,0,0,0,0,0,0,0] i, ![9,9,10,10,11,11,0,0,0,0,0,0] i)
    else
      (![1,0,3,2,5,4,0,0,0,0,0,0] i, ![10,11,11,9,9,10,0,0,0,0,0,0] i)
  else if i < 9 then
    (![6,6,7,7,8,8,0,0,0,0,0,0] j, ![5,2,1,4,3,0,0,0,0,0,0,0] j)
  else if h then
    (![9,9,10,10,11,11,0,0,0,0,0,0] j, ![5,2,1,4,3,0,0,0,0,0,0,0] j)
  else
    (![10,11,11,9,9,10,0,0,0,0,0,0] j, ![1,0,3,2,5,4,0,0,0,0,0,0] j)

private lemma partner_table : ∀ h i j, D h i j = 18 →
    let (u,v) := partner h i j
    D h u v = 18 ∧ partner h u v = (i,j) ∧ corners h i j = {u,v} ∧
    corners h j i = {u,v} ∧ D h i u = 9 ∧ D h i v = 9 ∧ D h j u = 9 ∧ D h j v = 9 := by
  decide +kernel

lemma corner_count : ∀ h i k, D h i k = 9 →
    (univ.filter fun j => D h i j = 18 ∧ D h j k = 9).card + linkSize h i k = 2 := by
  decide +kernel

lemma link_count : ∀ h i, (univ.filter fun k => D h i k = 9).card = 4 ∧
    ∑ k ∈ univ.filter (fun k => D h i k = 9), linkSize h i k = 4 := by decide +kernel

variable {p : E} {F : Finset E} (f : Fan F p)

lemma sum_radial (g : E → ℝ) : ∑ q ∈ first F p, g q = ∑ i, g (f.v i) := by
  have he : first F p = univ.image f.v := coe_injective (by
    rw [coe_image,coe_univ,Set.image_univ,f.cover])
  rw [he,sum_image f.inj.injOn]

def arm (Z : ℝ) (ij : I × I) :=
  ∑ k ∈ corners f.h ij.1 ij.2, deviation Z (f.v ij.1) (f.v k)

lemma arm_total (Z : ℝ) : ∑ ij ∈ orderedShell f.h 18, f.arm Z ij = equator F p Z := by
  rw [orderedShell,sum_filter,Fintype.sum_prod_type,equator,f.sum_radial]
  apply sum_congr rfl
  intro i _
  rw [f.sum_radial]
  simp only [arm,corners,sum_filter,ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [f.bond,linkWeight,f.triangle_size]
  by_cases hik : D f.h i k = 9
  · simp only [hik,true_and,ite_true,← ite_and,← sum_filter,sum_const,nsmul_eq_mul]
    have t := corner_count _ _ _ hik
    have z : ((univ.filter fun j => D f.h i j = 18 ∧ D f.h j k = 9).card : ℝ) +
        linkSize f.h i k = 2 := by exact_mod_cast t
    rw [eq_sub_of_add_eq z]
  · simp [hik]

/-- A local inequality on a square suffices to compare the two
directed sums without choosing a global orientation for the cells. -/
lemma paired (g : I × I → ℝ) (K : ℝ)
    (cost : ∀ i j u v, D f.h i j = 18 → D f.h u v = 18 →
      corners f.h i j = {u,v} → corners f.h j i = {u,v} →
      corners f.h u v = {i,j} → corners f.h v u = {i,j} →
      Square (f.v i) (f.v j) (f.v u) (f.v v) →
      -K ≤ g (i,j)+g (j,i)+g (u,v)+g (v,u)) :
    -6*K ≤ ∑ z ∈ orderedShell f.h 18, g z := by
  let T := orderedShell f.h 18
  let b := fun z : I × I => partner f.h z.1 z.2
  have mb (z) (hz : z ∈ T) : b z ∈ T ∧ b (b z) = z := by
    have t := partner_table f.h z.1 z.2 (mem_filter.mp hz).2
    simp only [Prod.mk.eta] at t
    exact ⟨mem_filter.mpr ⟨mem_univ _,t.1⟩,t.2.1⟩
  have s₁ (a : I × I → ℝ) : ∑ z ∈ T, a (b z) = ∑ z ∈ T, a z :=
    sum_nbij' b b (fun _ h => (mb _ h).1) (fun _ h => (mb _ h).1)
      (fun _ h => (mb _ h).2) (fun _ h => (mb _ h).2) (fun _ _ => rfl)
  have sw (z : I × I) (hz : z ∈ T) : z.swap ∈ T :=
    mem_filter.mpr ⟨mem_univ _,(symmetric _ _ _).trans (mem_filter.mp hz).2⟩
  have s₂ : ∑ z ∈ T, g z.swap = ∑ z ∈ T, g z :=
    sum_nbij' Prod.swap Prod.swap sw sw (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have t : ∑ _z ∈ T, -K ≤ ∑ z ∈ T, (g z+g z.swap+g (b z)+g (b z).swap) := by
    apply sum_le_sum
    rintro ⟨i,j⟩ hz
    have h : D f.h i j = 18 := (mem_filter.mp hz).2
    have e := partner_table _ _ _ h
    obtain ⟨u,v,hb⟩ : ∃ u v, partner f.h i j = (u,v) := ⟨_,_,rfl⟩
    rw [hb] at e
    obtain ⟨d,r,c₁,c₂,a₁,a₂,a₃,a₄⟩ := e
    have e' := partner_table _ _ _ d
    rw [r] at e'
    change -K ≤ g (i,j)+g (j,i)+g (partner f.h i j)+g (partner f.h i j).swap
    rw [hb]
    exact cost i j u v h d c₁ c₂ e'.2.2.1 e'.2.2.2.1
      ⟨f.diagonal h,f.diagonal d,f.bond.mpr a₁,f.bond.mpr a₂,f.bond.mpr a₃,f.bond.mpr a₄⟩
  have k : T.card = 24 := (shell_counts _).2.1
  rw [sum_const,nsmul_eq_mul,k,sum_add_distrib,sum_add_distrib,sum_add_distrib,s₁ g,
    s₁ (fun z => g z.swap),s₂] at t
  push_cast at t
  change -6*K ≤ ∑ z ∈ T, g z
  linarith only [t]
end Star.Fan
end Mie
