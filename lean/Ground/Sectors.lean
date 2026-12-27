import Ground.Degree

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1800000

structure Box where
  x : ℕ
  y : ℕ
  w : ℕ
  h : ℕ
  deriving DecidableEq, Repr

def Inside (b : Box) (x y : ℝ) : Prop :=
  b.x ≤ x ∧ x ≤ b.x + (b.w:ℝ) ∧ b.y ≤ y ∧ y ≤ b.y + (b.h:ℝ)

def az (y h : ℕ) : Box := ⟨12000,y,0,h⟩

def windows : Finset (Box × Box) :=
  {(az 14105 1,az 21158 1), (az 16386 480,az 25719 947), (az 16866 466,az 26200 466)} ∪
    ((range 11).image fun j => (az (16386+150*j) 150,az (23438+150*j) 151)) ∪
    ((range 11).image fun j => (az 14105 1,az (23438+150*j) 151))

def Fits (t u : ℝ) : Prop :=
  ∃ w ∈ windows, Inside w.1 12000 t ∧ Inside w.2 12000 u

def Narrow (x : ℝ) : Prop := 7052.87 ≤ x ∧ x ≤ 7052.88

lemma interval {x : ℝ} (l : 16386 ≤ x) (u : x ≤ 18001) :
    ∃ i ∈ range 11, 16386+150*(i:ℝ) ≤ x ∧ x ≤ 16536+150*(i:ℝ) := by
  let i := ⌊(x-16386)/150⌋₊
  have a : (i:ℝ) ≤ (x-16386)/150 := Nat.floor_le (by linarith)
  have b : (x-16386)/150 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have h : (i:ℝ) < 11 := by linarith
  exact ⟨i,mem_range.mpr (by exact_mod_cast h),by linarith,by linarith⟩

variable {i j k l : ℝ} {V : Finset E} {p : E} {x : E → ℝ}
lemma three_fit (hi : Narrow i) (hj : Narrow j) (hk : Narrow k) :
    Fits (i+j) (i+j+k) := by
  refine ⟨(az 14105 1,az 21158 1),by simp [windows],?_⟩
  unfold Narrow at *
  norm_num [Inside,az]
  <;> constructor <;> constructor <;> linarith

lemma one_fit (hi : Narrow i) (hj : 9334 ≤ j) (hk : 9334 ≤ k) (hl : 9334 ≤ l)
    (e : i+j+k+l=36000) : Fits (i+j) (i+j+k) := by
  unfold Narrow at hi
  by_cases h : i+j ≤ 16866
  · refine ⟨(az 16386 480,az 25719 947),by simp [windows],?_⟩
    norm_num [Inside,az]
    <;> constructor <;> constructor <;> linarith
  · refine ⟨(az 16866 466,az 26200 466),by simp [windows],?_⟩
    norm_num [Inside,az]
    <;> constructor <;> constructor <;> linarith

lemma alt_fit (hi : Narrow i) (hj : 9334 ≤ j) (hk : Narrow k)
    (e : i+j ≤ 18001) : Fits (i+j) (i+j+k) := by
  unfold Narrow at *
  obtain ⟨r,hr,l,u⟩ := interval (by linarith) e
  refine ⟨_,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hr)),?_⟩
  norm_num [Inside,az]
  <;> constructor <;> constructor <;> linarith

lemma adj_fit (hi : Narrow i) (hj : Narrow j) (hk : 9334 ≤ k)
    (e : i+k ≤ 18001) : Fits (i+j) (i+j+k) := by
  unfold Narrow at *
  obtain ⟨r,hr,l,u⟩ := interval (by linarith) e
  refine ⟨_,mem_union_right _ (mem_image_of_mem _ hr),?_⟩
  norm_num [Inside,az]
  <;> constructor <;> constructor <;> linarith

def Chosen (V : Finset E) (p : E) (x : E → ℝ) : Prop :=
  ∃ i j k l, Cycle V p x i j k l ∧ Narrow i ∧ Fits (i+j) (i+j+k)

lemma chooseThree (g : Cycle V p x i j k l) (hi : Narrow i) (hj : Narrow j)
    (hk : Narrow k) : Chosen V p x :=
  ⟨_,_,_,_,g,hi,three_fit hi hj hk⟩

lemma chooseOne (g : Cycle V p x i j k l) (hi : Narrow i) (hj : 9334 ≤ j)
    (hk : 9334 ≤ k) (hl : 9334 ≤ l) : Chosen V p x := by
  have h : i+j+k+l=36000 := by obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := g; exact h.2
  exact ⟨_,_,_,_,g,hi,one_fit hi hj hk hl h⟩

lemma chooseAlt (g : Cycle V p x i j k l) (hi : Narrow i) (hj : 9334 ≤ j)
    (hk : Narrow k) (hl : 9334 ≤ l) : Chosen V p x := by
  have h : i+j+k+l=36000 := by obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := g; exact h.2
  by_cases w : i+j ≤ 18001
  · exact ⟨_,_,_,_,g,hi,alt_fit hi hj hk w⟩
  · exact ⟨_,_,_,_,g.rotate.rotate,hk,alt_fit hk hl hi (by linarith)⟩

lemma chooseAdj (g : Cycle V p x i j k l) (hi : Narrow i) (hj : Narrow j)
    (hk : 9334 ≤ k) (hl : 9334 ≤ l) : Chosen V p x := by
  have h : i+j+k+l=36000 := by obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := g; exact h.2
  by_cases w : i+k ≤ 18001
  · exact ⟨_,_,_,_,g,hi,adj_fit hi hj hk w⟩
  · exact ⟨_,_,_,_,g.mirror.rotate.rotate,hj,adj_fit hj hi hl (by linarith)⟩

theorem Quad.choose {y a b c d} (q : Quad V p x y a b c d) : Chosen V p x := by
  have g := q.init
  have g1 := g.rotate
  have g2 := g1.rotate
  have g3 := g2.rotate
  rcases q.one with i|i <;> rcases q.two with j|j <;> rcases q.three with k|k <;>
    rcases q.four with l|l
  · linarith
  · exact chooseThree g i j k
  · exact chooseThree g3 l i j
  · exact chooseAdj g i j k l
  · exact chooseThree g2 k l i
  · exact chooseAlt g i j k l
  · exact chooseAdj g3 l i j k
  · exact chooseOne g i j k l
  · exact chooseThree g1 j k l
  · exact chooseAdj g1 j k l i
  · exact chooseAlt g1 j k l i
  · exact chooseOne g1 j k l i
  · exact chooseAdj g2 k l i j
  · exact chooseOne g2 k l i j
  · exact chooseOne g3 l i j k
  · linarith
end Ground.Star
