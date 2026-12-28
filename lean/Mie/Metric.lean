import Mie.Fit
import Mie.Support
noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E Rotation Idx)
open Ground.Star Finset Real
namespace Mie.Star
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def triples (h : Bool) : I → Idx :=
  ![(3,0,0),(0,3,0),(-3,3,0),(-3,0,0),(0,-3,0),(3,-3,0),
    (0,0,3),(-3,0,3),(0,-3,3),
    if h then (2,2,-3) else (0,0,-3),
    if h then (-1,2,-3) else (3,0,-3),
    if h then (2,-1,-3) else (0,3,-3)]

lemma std_thirds (h : Bool) (i : I) : std h i = (1/3:ℝ) • Ground.site (triples h i) := by
  cases h <;> fin_cases i <;> ext a <;> fin_cases a <;>
    simp [std,fcc,Ground.site,triples,Ground.vec] <;> ring

lemma dist_codes : ∀ h i j, q (triples h i - triples h j) = D h i j ∧
    (D h i j = 0 ∨ D h i j = 9 ∨ D h i j = 18 ∨ D h i j = 24 ∨
      D h i j = 27 ∨ D h i j = 33 ∨ D h i j = 36) := by decide +kernel

lemma std_sq (h : Bool) (i j : I) : dist (std h i) (std h j) ^ 2 = D h i j / (9:ℝ) := by
  rw [std_thirds,std_thirds,dist_eq_norm_sub,← smul_sub,← Ground.site_sub,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,site_sq,(dist_codes _ _ _).1]
  push_cast; ring

variable {m n ε : ℝ} {F : Finset E} {p : E}

lemma Fan.compare (f : Fan F p) (hd : Deep n F p 5) (H : Ground.L12) (s : Steep m n)
    (hp : p ∈ F) (ht : 0 ≤ ε ∧ ε ≤ 0.000001) (hl : LocalError ε F p) (i j : I) :
    |dist (f.v i) (f.v j) - dist (std f.h i) (std f.h j)| ≤ 226*ε := by
  obtain ⟨Q,hq⟩ := hd.fit H s hp f ht hl
  have e : dist (p + Q (std f.h i)) (p + Q (std f.h j)) = dist (std f.h i) (std f.h j) := by
    rw [dist_add_left,Q.isometry.dist_eq]
  have h₁ := dist_triangle (f.v i) (p+Q (std f.h i)) (f.v j)
  have h₂ := dist_triangle (p+Q (std f.h i)) (p+Q (std f.h j)) (f.v j)
  have h₃ := dist_triangle (p+Q (std f.h i)) (f.v i) (p+Q (std f.h j))
  have h₄ := dist_triangle (f.v i) (f.v j) (p+Q (std f.h j))
  rw [dist_comm _ (f.v j)] at h₂
  have hi := hq i
  have hj := hq j
  have ri := dist_comm (f.v i) (p+Q (std f.h i))
  have rj := dist_comm (f.v j) (p+Q (std f.h j))
  have rk := dist_comm (f.v j) (p+Q (std f.h i))
  rw [abs_le]
  constructor <;> linarith

lemma Fan.nonbond (f : Fan F p) (hd : Deep n F p 5) (H : Ground.L12) (s : Steep m n)
    (hp : p ∈ F) {i j : I} (hne : 1.03 < dist (f.v i) (f.v j)) :
    1.41 < dist (f.v i) (f.v j) := by
  have ne : i ≠ j := by rintro rfl; rw [dist_self] at hne; norm_num at hne
  have hg := (distinct f.h i j ne).resolve_left fun h => hne.not_ge (f.bond.mpr h).2
  have hu : 18 ≤ D f.h i j := by have := (dist_codes f.h i j).2; omega
  have hu' : (18:ℝ) ≤ D f.h i j := by exact_mod_cast hu
  have hs := std_sq f.h i j
  have hh : 1.414 ≤ dist (std f.h i) (std f.h j) := by
    nlinarith [dist_nonneg (x := std f.h i) (y := std f.h j)]
  have hb := delta_bounds s
  have h := f.compare hd H s hp ⟨hb.1.le,hb.2⟩ hd.local_error i j
  linarith [(abs_le.mp h).1]

private lemma ideal_support (Q : Rotation) (h : Bool) (x : E) :
    ∃ i : I, ‖x-Q (std h i)‖^2 ≤ ‖x‖^2 + 1 - 1.4142*‖x‖ := by
  obtain ⟨i,hi⟩ := support (Q.symm x) h
  rw [Q.symm.norm_map,← Q.inner_map_map, Q.apply_symm_apply] at hi
  have hr : (1.4142:ℝ) ≤ √2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  have hu := mul_le_mul_of_nonneg_left hi (sqrt_nonneg 2)
  rw [← mul_assoc,← sq,sq_sqrt (by norm_num)] at hu
  refine ⟨i,?_⟩
  rw [norm_sub_sq_real,Q.norm_map,std_unit]
  linarith [mul_le_mul_of_nonneg_right hr (norm_nonneg x)]

lemma Fan.support (f : Fan F p) (hd : Deep n F p 5) (H : Ground.L12) (s : Steep m n)
    (hp : p ∈ F) (y : E) (hy : dist p y ≤ 1.90) :
    ∃ i : I, dist (f.v i) y ^ 2 ≤ 1 + dist p y ^2 - 1.4142 * dist p y + 0.001 := by
  obtain ⟨hl,hu⟩ := delta_bounds s
  obtain ⟨Q,hq⟩ := hd.fit H s hp f ⟨hl.le,hu⟩ hd.local_error
  obtain ⟨i,hi⟩ := ideal_support Q f.h (y-p)
  let z := p+Q (std f.h i)
  have e : dist z y = ‖y-p-Q (std f.h i)‖ := by
    rw [dist_comm,dist_eq_norm_sub]; unfold z; rw [sub_add_eq_sub_sub]
  rw [← e,← dist_eq_norm_sub,dist_comm y p] at hi
  have h₁ : dist p z = 1 := by
    simp [z,dist_eq_norm_sub,std_unit]
  have h₂ : dist z y ≤ 2.9 := by linarith [dist_triangle_left z y p,dist_comm z p,dist_comm p y]
  have h₃ : dist (f.v i) z ≤ 0.000113 := by
    change dist (f.v i) (p+Q (std f.h i)) ≤ _
    linarith [hq i]
  have h₄ := dist_triangle (f.v i) z y
  refine ⟨i,?_⟩
  have h₅ := pow_le_pow_left₀ dist_nonneg
    (show dist (f.v i) y ≤ 0.000113+dist z y by linarith) 2
  linarith only [h₅,hi,h₂]
end Mie.Star
