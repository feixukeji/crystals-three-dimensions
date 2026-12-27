import Ground.Plus
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

/-- In-plane coordinates in thirds of the two primitive translations.
One step in the last coordinate has height √(2/3). -/
structure Chart where
  o : E
  Q : Rotation

def D (i j k : ℝ) := i^2+j^2+i*j+6*k^2
def Chart.pt (c : Chart) (i j k : ℝ) :=
  c.o + c.Q (vec ((i-k)/3) ((j-k)/3) k)
def Chart.shift (c : Chart) (i j k : ℝ) : Chart := ⟨c.pt i j k,c.Q⟩

variable {X : Set E} {c : Chart} {i j k : ℝ}

@[simp] lemma Chart.pt_zero (c : Chart) : c.pt 0 0 0 = c.o := by simp [pt]
lemma Chart.shift_pt (c : Chart) (a b d i j k : ℝ) :
    (c.shift a b d).pt i j k = c.pt (a+i) (b+j) (d+k) := by
  simp only [pt,shift,add_assoc,← map_add,vec_add]
  congr 3 <;> ring

lemma Chart.ds (c : Chart) (a b d i j k : ℝ) :
    9*dist (c.pt a b d) (c.pt i j k)^2 = D (a-i) (b-j) (d-k) := by
  rw [pt,pt,dist_add_left,c.Q.isometry.dist_eq,dist_eq_norm_sub,vec_sub,vec_sq,D]
  ring
lemma Chart.ds0 (c : Chart) (i j k : ℝ) :
    9*dist c.o (c.pt i j k)^2 = D i j k := by
  simpa [dist_comm c.o] using c.ds i j k 0 0 0

lemma D_nonneg (i j : ℝ) : 0 ≤ i^2+j^2+i*j := by nlinarith [sq_nonneg (i+j)]
lemma Chart.inj (c : Chart) {a b d : ℝ} (h : c.pt a b d = c.pt i j k) :
    a = i ∧ b = j ∧ d = k := by
  have t := c.ds a b d i j k
  rw [h,dist_self,D] at t
  have l : (a-i)^2+(b-j)^2+12*(d-k)^2 ≤ 0 := by linarith [sq_nonneg (a-i+(b-j))]
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (a-i),sq_nonneg (b-j),sq_nonneg (d-k)]
lemma Chart.surj (c : Chart) (v : E) : ∃ i j k, c.pt i j k = v := by
  obtain ⟨i,j,k,h⟩ := vec_surj (c.Q.symm (v-c.o))
  refine ⟨3*i+k,3*j+k,k,?_⟩
  simp [pt, show (3*i:ℝ)/3 = i by ring,show (3*j:ℝ)/3 = j by ring,h]

def Sheet (c : Chart) (X : Set E) :=
  ∀ a b : ℤ, c.pt (3*a) (3*b) 0 ∈ X

lemma Sheet.center (s : Sheet c X) : c.o ∈ X := by simpa using s 0 0
lemma Sheet.shift (s : Sheet c X) (i j : ℤ) : Sheet (c.shift (3*i) (3*j) 0) X := by
  intro a b
  simpa [Chart.shift_pt,mul_add] using s (i+a) (j+b)

lemma plane_exists (A : Layers) (p : Packing X) (t : Twelve X) {x : E} (hx : x ∈ X) :
    ∃ Q : Rotation, Sheet ⟨x,Q⟩ X := by
  obtain ⟨L,e,_,h⟩ := A X p t
  obtain ⟨Y,hy,hx'⟩ := Set.mem_sUnion.mp (e ▸ hx : x ∈ ⋃₀ L)
  obtain ⟨o,Q,rfl⟩ := h Y hy
  obtain ⟨_,⟨m,n,rfl⟩,rfl⟩ := hx'
  let c : Chart := ⟨o,Q⟩
  have s : Sheet c X := by
    intro i j
    rw [e]
    refine Set.mem_sUnion.mpr ⟨_,hy,_,⟨i,j,rfl⟩,?_⟩
    simp [c,Chart.pt]
    <;> ring_nf
  have hs := s.shift m n
  refine ⟨Q,?_⟩
  simpa [Chart.shift,Chart.pt,c] using (show Sheet _ X from hs)

/-- A planar point belongs to a closed triangle whose vertices are sites. -/
lemma triangle_coords (i j : ℝ) : ∃ a b : ℤ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    0 ≤ (i-3*a)*s ∧ 0 ≤ (j-3*b)*s ∧ (i-3*a)*s+(j-3*b)*s ≤ 3 := by
  let a := ⌊i/3⌋
  let b := ⌊j/3⌋
  have l : (a:ℝ) ≤ i/3 := Int.floor_le _
  have r : i/3 < a+1 := Int.lt_floor_add_one _
  have l' : (b:ℝ) ≤ j/3 := Int.floor_le _
  have r' : j/3 < b+1 := Int.lt_floor_add_one _
  by_cases h : (i-3*a)+(j-3*b) ≤ 3
  · exact ⟨a,b,1,Or.inl rfl,by push_cast; linarith,by push_cast; linarith,by push_cast; linarith⟩
  · refine ⟨a+1,b+1,-1,Or.inr rfl,?_⟩
    push_cast; constructor <;> [skip; constructor] <;> linarith

private lemma triangle_cover {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v ≤ 3)
    (h₁ : 9 ≤ D u v w) (h₂ : 9 ≤ D (u-3) v w) (h₃ : 9 ≤ D u (v-3) w) :
    1 ≤ w^2 ∧ (w^2 = 1 → u = 1 ∧ v = 1) := by
  have h := add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h₁))
    (mul_nonneg hu (sub_nonneg.mpr h₂))) (mul_nonneg hv (sub_nonneg.mpr h₃))
  unfold D at h
  have b : (u-1)^2+(v-1)^2+(u+v-2)^2 ≤ 12*(w^2-1) := by linarith
  constructor
  · nlinarith [sq_nonneg (u-1),sq_nonneg (v-1),sq_nonneg (u+v-2)]
  · intro he
    constructor <;> nlinarith [sq_nonneg (u-1),sq_nonneg (v-1),sq_nonneg (u+v-2)]

lemma Sheet.cover (s : Sheet c X) (p : Packing X) (hy : c.pt i j k ∈ X) :
    (∃ a b : ℤ, i = 3*a ∧ j = 3*b ∧ k = 0) ∨
    (1 ≤ k^2 ∧ (k^2 = 1 → ∃ a b l : ℤ, (l = 1 ∨ l = -1) ∧ i = 3*a+l ∧ j = 3*b+l)) := by
  by_cases h : ∃ a b : ℤ, c.pt i j k = c.pt (3*a) (3*b) 0
  · obtain ⟨a,b,e⟩ := h
    exact Or.inl ⟨a,b,c.inj e⟩
  right
  have lo (a b : ℤ) : 9 ≤ D (i-3*a) (j-3*b) k := by
    have u := p hy (s a b) (fun e => h ⟨a,b,e⟩)
    have d := c.ds i j k (3*a) (3*b) 0
    rw [sub_zero] at d
    nlinarith
  obtain ⟨a,b,l,hl,h₁,h₂,h₃⟩ := triangle_coords i j
  have e := lo a b
  have f := lo (a+l) b
  have g := lo a (b+l)
  unfold D at e f g
  have u := triangle_cover (w := k) h₁ h₂ h₃
    (by unfold D; rcases hl with rfl|rfl <;> push_cast <;> linarith)
    (by unfold D; rcases hl with rfl|rfl <;> push_cast at * <;> linarith)
    (by unfold D; rcases hl with rfl|rfl <;> push_cast at * <;> linarith)
  refine ⟨u.1,fun he => ⟨a,b,l,hl,?_⟩⟩
  obtain ⟨v,w⟩ := u.2 he
  rcases hl with rfl|rfl <;> push_cast at * <;> constructor <;> linarith

end Ground
