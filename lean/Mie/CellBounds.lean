import Mie.Variation
import Mie.Counting

noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset Real
namespace Mie
open Hcp
variable {F : Finset E} {p : E} {m n ε : ℝ}
set_option maxHeartbeats 1000000

private lemma second_lower (s : Steep m n) {r : ℝ} (hr : 0 ≤ r)
    (ht : 0 ≤ ε ∧ ε ≤ 0.000001) (hd : |r^2-2| ≤ 12.2*ε) :
    W m n 2 - 12.2*lip n*ε ≤ V m n r := by
  have hl : 1.999 ≤ r^2 := by linarith [abs_le.mp hd]
  have b := slope_drop s (by norm_num : (1:ℝ) ≤ 1.999) (le_refl _)
    (by norm_num : (1.999:ℝ) ≤ 2) hl
  rw [W_eq m n (sq_nonneg _),sqrt_sq hr,← lip] at b
  linarith only [b,mul_le_mul_of_nonneg_left hd (lip_nn n)]

private lemma higher_lower (s : Steep m n) {r z : ℝ}
    (ht : 0 ≤ ε ∧ ε ≤ 0.000001) (hz : 8/3 ≤ z) (hz' : z ≤ 3)
    (hd : |r-√z| ≤ 226*ε) :
    W m n z - 0.001*lip n*ε ≤ V m n r := by
  have he := sq_sqrt (by linarith : 0 ≤ z)
  have hl : 1.63 ≤ √z := by nlinarith [sqrt_nonneg z]
  have hu : √z ≤ 1.74 := by nlinarith
  have hr : 1.629 ≤ r := by linarith [abs_le.mp hd]
  have h₂ : 2.64 ≤ r^2 := by nlinarith
  have h₃ : |r^2-z| ≤ 1000*ε := by
    rw [show r^2-z = (r-√z)*(r+√z) by linarith,abs_mul]
    have hb : |r+√z| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith [abs_le.mp hd]⟩
    linarith only [mul_le_mul hd hb (abs_nonneg _) (by linarith : 0 ≤ 226*ε),ht.1]
  have b := slope_drop s (by norm_num) (lipschitz_high s) (by linarith : 2.64 ≤ z) h₂
  rw [W_eq m n (sq_nonneg _),sqrt_sq (by linarith : 0 ≤ r)] at b
  linarith only [b,mul_le_mul_of_nonneg_left h₃ (lip_nn n)]

def allowance (m n ε : ℝ) (k : ℕ) :=
  (if k = 18 then (W m n 2 - 12.2*lip n*ε)/4 else 0) +
  (if k = 24 then (W m n (8/3) - 0.001*lip n*ε)/3 else 0) +
  (if k = 27 then (W m n 3 - 0.001*lip n*ε)/2 else 0)

namespace Star.Fan
variable (f : Fan F p)

lemma pair_lower (H : Ground.L12) (s : Steep m n) (hp : p ∈ F) (hd : Deep n F p 15)
    (ht : 0 ≤ ε ∧ ε ≤ 0.000001) (hl : LocalError ε F p) (i j : I) :
    allowance m n ε (D f.h i j) ≤
    band m n (f.v i) (f.v j) / (commonSites F (f.v i) (f.v j)).card := by
  have h₅ := hd.restrict p (r := 5) (by norm_num)
  have hc := f.compare h₅ H s hp ht hl i j
  have hs := std_sq f.h i j
  have hn := dist_nonneg (x := std f.h i) (y := std f.h j)
  have he : dist (std f.h i) (std f.h j) = √(D f.h i j / (9:ℝ)) := by
    rw [← hs,sqrt_sq hn]
  by_cases rg : 9 < D f.h i j ∧ D f.h i j ≤ 27
  · have hb : 1.2 < dist (f.v i) (f.v j) ∧ dist (f.v i) (f.v j) ≤ 1.90 := by
      have hq : (D f.h i j:ℝ) ≤ 27 := by exact_mod_cast rg.2
      have hu : dist (std f.h i) (std f.h j) ≤ 1.74 := by nlinarith
      exact ⟨by linarith [f.long i j rg.1],by linarith [abs_le.mp hc]⟩
    rw [band,ite_eq_left hb,f.multiplicity H s (hd.restrict p (by norm_num)) hp rg.1]
    rw [he] at hc
    have cases : D f.h i j = 18 ∨ D f.h i j = 24 ∨ D f.h i j = 27 := by
      have := (dist_codes f.h i j).2; omega
    rcases cases with k|k|k
    · obtain ⟨_,_,_,_,_,_,_,ht',_⟩ := h₅.diagonal_error H s ht hl hp f k
      norm_num [k,allowance,mult]
      linarith only [second_lower s dist_nonneg ht ht']
    · rw [k] at hc
      rw [show ((24:ℕ):ℝ)/9 = 8/3 by norm_num] at hc
      norm_num [k,allowance,mult]
      linarith only [higher_lower s ht le_rfl (by norm_num) hc]
    · rw [k] at hc
      rw [show ((27:ℕ):ℝ)/9 = 3 by norm_num] at hc
      norm_num [k,allowance,mult]
      linarith only [higher_lower s ht (by norm_num) le_rfl hc]
  · have e : ¬ (1.2 < dist (f.v i) (f.v j) ∧ dist (f.v i) (f.v j) ≤ 1.90) := by
      rintro ⟨l,u⟩
      have d : 1.19 < dist (std f.h i) (std f.h j) ∧ dist (std f.h i) (std f.h j) < 1.901 := by
        constructor <;> linarith [abs_le.mp hc]
      have dt : (9:ℝ) < D f.h i j ∧ (D f.h i j:ℝ) < 33 := by constructor <;> nlinarith
      have dh : 9 < D f.h i j ∧ D f.h i j < 33 := by exact_mod_cast dt
      have := (dist_codes f.h i j).2; omega
    simp [band,e,allowance,show D f.h i j ≠ 18 by omega,show D f.h i j ≠ 24 by omega,
      show D f.h i j ≠ 27 by omega]

lemma table (H : Ground.L12) (s : Steep m n) (hp : p ∈ F) (hd : Deep n F p 15)
    (ht : 0 ≤ ε ∧ ε ≤ 0.000001) (hl : LocalError ε F p) :
    (∑ ij : I × I, allowance m n ε (D f.h ij.1 ij.2)) ≤ cellTerms m n F p := by
  have he : first F p = univ.image f.v := coe_injective (by
    rw [coe_image,coe_univ,Set.image_univ,f.cover])
  rw [cellTerms,ite_eq_left hd,he,Fintype.sum_prod_type]
  simp only [sum_image f.inj.injOn]
  exact sum_le_sum (fun i _ => sum_le_sum fun j _ => f.pair_lower H s hp hd ht hl i j)

end Star.Fan
end Mie
