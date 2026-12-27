import Ground.Fixed
noncomputable section
open Finset
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1800000

def band (r : ℕ) := if r < 8 then 800 else if r < 15 then 400 else 200
def cell (r j : ℕ) := Box.mk (200*r) (band r*j) 200 (band r)
def Belt (b : Box) : Prop :=
  (∃ r : Fin 51, ∃ j : Fin 180, b = cell r j ∧ b.y < 36000 ∧ (r.val ≠ 35 ∨ j.val ≠ 53)) ∨
  b = ⟨7000,10600,100,200⟩ ∨ b = ⟨7100,10600,100,200⟩

lemma belt_cover {x y : ℝ} (l : 0 ≤ x) (u : x ≤ 10200)
    (lo : 0 ≤ y) (up : y < 36000) : ∃ b, Belt b ∧ valid b ∧ Inside b x y := by
  let r := min ⌊x/200⌋₊ 50
  have hr : r < 51 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have g : 200*(r:ℝ) ≤ x ∧ x ≤ 200*(r:ℝ)+200 := by
    have t := Nat.floor_le (show 0 ≤ x/200 by linarith)
    have b := Nat.lt_floor_add_one (x/200)
    unfold r
    rw [Nat.cast_min,Nat.cast_ofNat,min_def]
    split <;> constructor <;> linarith
  have choices : band r = 800 ∨ band r = 400 ∨ band r = 200 := by
    unfold band
    split_ifs <;> simp
  have h : (200:ℝ) ≤ band r := by
    rcases choices with e|e|e <;> rw [e] <;> norm_num
  let j := ⌊y/band r⌋₊
  have bp : (0:ℝ) < band r := by linarith
  have t : (j:ℝ)*band r ≤ y := (le_div_iff₀ bp).mp (Nat.floor_le (div_nonneg lo bp.le))
  have tj : y < ((j:ℝ)+1)*band r := (div_lt_iff₀ bp).mp (Nat.lt_floor_add_one _)
  have hj : j < 180 := by
    have m : (j:ℝ) < 180 := by nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)]
    exact_mod_cast m
  have hy : (cell r j).y < 36000 := by
    change band r*j < _
    exact_mod_cast (show (band r:ℝ)*j < 36000 by linarith)
  have hv : valid (cell r j) := by
    simp only [valid,cell,mid] at *
    rcases choices with e|e|e <;> rw [e] at hy ⊢ <;> omega
  have hxy : Inside (cell r j) x y := by
    simp only [Inside,cell]
    push_cast
    exact ⟨g.1,g.2,by linarith,by linarith⟩
  by_cases e : r ≠ 35 ∨ j ≠ 53
  · exact ⟨_,Or.inl ⟨⟨r,hr⟩,⟨j,hj⟩,rfl,hy,e⟩,hv,hxy⟩
  push Not at e
  rw [e.1,e.2] at hxy
  norm_num [Inside,cell,band] at hxy
  rcases le_total x 7100 with a|a
  · refine ⟨_,Or.inr (Or.inl rfl),?_,?_⟩
    · norm_num [valid,mid]
    · norm_num [Inside]; exact ⟨hxy.1,a,hxy.2.2⟩
  · refine ⟨_,Or.inr (Or.inr rfl),?_,?_⟩
    · norm_num [valid,mid]
    · norm_num [Inside]; exact ⟨a,hxy.2⟩

lemma windows_valid : ∀ t ∈ windows, valid t.1 ∧ valid t.2 := by
  unfold valid
  decide +kernel
end Ground.Star
