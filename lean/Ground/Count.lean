import Ground.Stack
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

open Finset

def num (l k : ℤ) (a : XY) : ℤ := planeQ (3*a.1+l,3*a.2+l)+6*k^2
def window (l k : ℤ) := (Icc (-3:ℤ) 3 ×ˢ Icc (-3:ℤ) 3).filter
  (fun a : XY => 0 < num l k a ∧ num l k a ≤ 31)

def Spec (l k : ℤ) (n : ℕ) : Prop := (window l k).card ≤ n ∧
    (∀ a ∈ window l k, num l k a = 24 → (window l k).card < n)
instance (l k : ℤ) (n : ℕ) : Decidable (Spec l k n) := by unfold Spec; infer_instance

set_option maxRecDepth 8192 in
lemma count_table : Spec 0 0 12 ∧
    (∀ l ∈ ({1,-1} : Finset ℤ), Spec l 1 12 ∧ Spec l (-1) 12) ∧
    (∀ l ∈ ({2,0,-2} : Finset ℤ), Spec l 2 3 ∧ Spec l (-2) 3) := by decide +kernel

lemma mem_window {l k : ℤ} (hl : -2 ≤ l ∧ l ≤ 2) {a : XY}
    (hp : 0 < num l k a) (hu : num l k a ≤ 31) : a ∈ window l k := by
  refine mem_filter.mpr ⟨?_,hp,hu⟩
  have b (i : ℤ) (h : (3*i+l)^2 ≤ 62) : -3 ≤ i ∧ i ≤ 3 := by
    have : -7 ≤ 3*i+l ∧ 3*i+l ≤ 7 := by
      constructor <;> by_contra! nh
      · nlinarith [show 3*i+l ≤ -8 by omega]
      · nlinarith [show 8 ≤ 3*i+l by omega]
    omega
  simp only [num,planeQ] at hu
  rw [mem_product,mem_Icc,mem_Icc]
  have m := sq_nonneg ((3*a.1+l)+(3*a.2+l))
  exact ⟨b _ (by nlinarith),b _ (by nlinarith)⟩

def Chart.atSite (c : Chart) (l k : ℤ) (a : XY) :=
  c.pt (3*a.1+l) (3*a.2+l) k
def piece (c : Chart) (l k : ℤ) := (window l k).image (c.atSite l k)

lemma site_dist (c : Chart) (l k : ℤ) (a : XY) :
    9*dist c.o (c.atSite l k a)^2 = num l k a := by
  simp [Chart.atSite,Chart.ds0,D,num,planeQ]

lemma Spec.bound {l k : ℤ} {n : ℕ} (b : Spec l k n) (c : Chart) :
    (piece c l k).card ≤ n := card_image_le.trans b.1
lemma Spec.strict {l k : ℤ} {n : ℕ} (b : Spec l k n) {c : Chart}
    {y : E} (hy : y ∈ piece c l k) (d : dist c.o y ^ 2 = 8/3) : (piece c l k).card < n := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  refine lt_of_le_of_lt card_image_le (b.2 a ha ?_)
  apply Int.cast_injective (α := ℝ); push_cast; linarith [site_dist c l k a]

variable {X : Set E} {c : Chart}

lemma covered {l k : ℤ} (s : Sheet (c.shift l l k) X) (p : Packing X)
    (hl : -2 ≤ l ∧ l ≤ 2) {i j z : ℝ} (hy : c.pt i j z ∈ near X c.o 1.86)
    (b : (z-k)^2 < 1) : c.pt i j z ∈ piece c l k := by
  obtain ⟨hm,hn,hd⟩ := (mem_near p.sep).mp hy
  have u := s.cover (i := i-l) (j := j-l) (k := z-k) p (by simpa [Chart.shift_pt])
  obtain ⟨a,b,ha,hb,hk⟩ := u.resolve_right (fun h => b.not_ge h.1)
  have eq : c.atSite l k (a,b) = c.pt i j z := by
    unfold Chart.atSite
    dsimp
    rw [show 3*(a:ℝ)+l = i by linarith,show 3*(b:ℝ)+l = j by linarith,
        show (k:ℝ) = z by linarith]
  have d := site_dist c l k (a,b)
  rw [eq] at d
  refine mem_image.mpr ⟨(a,b), mem_window hl ?_ ?_,eq⟩
  · have : 0 < dist c.o (c.pt i j z) := dist_pos.mpr hn.symm
    exact_mod_cast (show (0:ℝ) < num l k (a,b) by nlinarith)
  · have h : (num l k (a,b):ℝ) < 32 := by nlinarith [show 0 ≤ dist c.o (c.pt i j z) from dist_nonneg]
    have : num l k (a,b) < 32 := by exact_mod_cast h
    omega

lemma Sheet.pair (s : Sheet c X) (p : Packing X) (t : Twelve X)
    (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ l ∈ ({1,-1} : Finset ℤ), ∃ m ∈ ({2,0,-2} : Finset ℤ),
      Sheet (c.shift l l r) X ∧ Sheet (c.shift m m (2*r)) X := by
  have h : (r:ℝ) = 1 ∨ (r:ℝ) = -1 := by exact_mod_cast hr
  obtain ⟨l,hl,u⟩ := s.next p t h
  obtain ⟨b,hb,v⟩ := u.next p t h
  refine ⟨l,by simpa using hl,l+b,by simp; omega,u,?_⟩
  have eq : (c.shift l l r).shift b b r = c.shift (l+b : ℤ) (l+b : ℤ) (2*r) := by
    simp only [Chart.shift,Chart.pt,add_assoc,← map_add,vec_add,Int.cast_add]
    congr 4 <;> ring
  rwa [← eq]


def Budget (o : E) (A : Finset E) (n : ℕ) :=
  A.card ≤ n ∧ (∀ y ∈ A, dist o y ^ 2 = 8/3 → A.card < n)

lemma Budget.join {o : E} {A B : Finset E} {n m : ℕ}
    (f : Budget o A n) (g : Budget o B m) : Budget o (A ∪ B) (n+m) := by
  obtain ⟨a,b⟩ := f
  obtain ⟨d,e⟩ := g
  have h := card_union_le A B
  refine ⟨by omega,fun y hy h' => ?_⟩
  rcases mem_union.mp hy with hy|hy
  · have := b y hy h'; omega
  · have := e y hy h'; omega

lemma Spec.budget {l k : ℤ} {n : ℕ} (b : Spec l k n) (c : Chart) :
    Budget c.o (piece c l k) n := ⟨b.bound c,fun _ m => b.strict m⟩

lemma offsets {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 2 ∨ b = 0 ∨ b = -2) :
    (-2 ≤ a ∧ a ≤ 2) ∧ (-2 ≤ b ∧ b ≤ 2) := by omega

lemma zones (k : ℝ) (h : k^2 < 9) : k^2 < 1 ∨ (k-1)^2 < 1 ∨ (k-2)^2 < 1 ∨
    (k- -1)^2 < 1 ∨ (k- -2)^2 < 1 := by
  by_cases m : k^2 < 1
  · exact .inl m
  by_cases n : 0 ≤ k
  · by_cases u : k < 2
    · exact .inr (.inl (by nlinarith))
    · exact .inr (.inr (.inl (by nlinarith)))
  · by_cases u : -2 < k
    · exact .inr (.inr (.inr (.inl (by nlinarith))))
    · exact .inr (.inr (.inr (.inr (by nlinarith))))

lemma bound_transfer {o : E} (p : Packing X) {F : Finset E} (h : Budget o F 42)
    (sub : near X o 1.86 ⊆ F) :
    (near X o 1.86).card ≤ 42 ∧
    (∀ y ∈ X, dist o y ^2 = 8/3 → (near X o 1.86).card < 42) := by
  have u := card_le_card sub
  refine ⟨u.trans h.1,fun y hy d => lt_of_le_of_lt u (h.2 y (sub ?_) d)⟩
  exact (mem_near p.sep).mpr ⟨hy,fun e => by norm_num [e] at d,by nlinarith⟩

lemma sub_pieces (s : Sheet c X) (p : Packing X) {a b d e : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 2 ∨ b = 0 ∨ b = -2)
    (hd : d = 1 ∨ d = -1) (he : e = 2 ∨ e = 0 ∨ e = -2)
    (u : Sheet (c.shift a a 1) X) (v : Sheet (c.shift b b 2) X)
    (w : Sheet (c.shift d d (-1)) X) (z : Sheet (c.shift e e (-2)) X) :
    near X c.o 1.86 ⊆ piece c 0 0 ∪ piece c a 1 ∪ piece c b 2 ∪
        piece c d (-1) ∪ piece c e (-2) := by
  have s₀ : Sheet (c.shift 0 0 0) X := by simpa [Chart.shift] using s
  intro y hy
  obtain ⟨i,j,k,rfl⟩ := c.surj y
  have h := ((mem_near p.sep).mp hy).2.2
  have h₁ := c.ds0 i j k
  unfold D at h₁
  have h₂ : k^2 < 9 := by nlinarith [D_nonneg i j,show 0 ≤ dist c.o (c.pt i j k) from dist_nonneg]
  simp only [mem_union]
  rcases zones k h₂ with m|m|m|m|m
  · exact .inl (.inl (.inl (.inl (covered (c := c) (l := 0) (k := 0) (by simpa using s₀)
      p (by norm_num) hy (by simpa using m)))))
  · exact .inl (.inl (.inl (.inr (covered (c := c) (l := a) (k := 1) (by simpa using u)
      p (offsets ha hb).1 hy (by simpa using m)))))
  · exact .inl (.inl (.inr (covered (c := c) (l := b) (k := 2) (by simpa using v)
      p (offsets ha hb).2 hy (by simpa using m))))
  · exact .inl (.inr (covered (c := c) (l := d) (k := -1) (by simpa using w)
      p (offsets hd he).1 hy (by simpa using m)))
  · exact .inr (covered (c := c) (l := e) (k := -2) (by simpa using z)
      p (offsets hd he).2 hy (by simpa using m))

lemma local_count (s : Sheet c X) (p : Packing X) (t : Twelve X) :
    (near X c.o 1.86).card ≤ 42 ∧
    (∀ y ∈ X, dist c.o y ^2 = 8/3 → (near X c.o 1.86).card < 42) := by
  obtain ⟨a,ha,b,hb,u,v⟩ := s.pair p t 1 (Or.inl rfl)
  obtain ⟨d,hd,e,he,w,z⟩ := s.pair p t (-1) (Or.inr rfl)
  norm_num at u v w z
  have a' := (count_table.2.1 a ha).1
  have b' := (count_table.2.2 b hb).1
  have d' := (count_table.2.1 d hd).2
  have e' := (count_table.2.2 e he).2
  have o := count_table.1
  simp only [mem_insert,mem_singleton] at ha hb hd he
  have budget := ((((o.budget c).join (a'.budget c)).join (b'.budget c)).join
    (d'.budget c)).join (e'.budget c)
  exact bound_transfer p budget (sub_pieces s p ha hb hd he u v w z)
end Ground
