import Ground.Uniform
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

open Finset

/-- The trivial group treats the finite case in the same sum as a period group. -/
structure Domain (X : Set E) (F : Finset E) (G : AddSubgroup E) : Prop where
  sub : (F : Set E) ⊆ X
  shift : ∀ t ∈ G, ∀ y, y + t ∈ X ↔ y ∈ X
  rep : ∀ x ∈ X, ∃! y, y ∈ F ∧ x-y ∈ G

variable {a : Params} {X : Set E} {F : Finset E} {G : AddSubgroup E}
  {x y : E} {R M : ℝ}

lemma domain_of (d : X = ↑F ∨ Cell X F) : ∃ G, Domain X F G := by
  rcases d with rfl|⟨_,s,G,_,h,u⟩
  · exact ⟨⊥,Set.Subset.rfl,by simp,fun x hx =>
      ⟨x,by simp [show x ∈ F from hx],fun y hy => by simpa [sub_eq_zero,eq_comm] using hy.2⟩⟩
  · exact ⟨G,s,h,u⟩

def Region (X : Set E) (R : ℝ) (y : E) := insert y (near X y R)
def Linked (X : Set E) (G : AddSubgroup E) (R : ℝ) (x y : E) :=
  ∃ z ∈ Region X R y, z-x ∈ G

lemma Domain.multiplicity (d : Domain X F G) (R : ℝ) (y : E) :
    (F.filter (fun x => Linked X G R x y)).card ≤ (Region X R y).card := by
  let S := F.filter (fun x => Linked X G R x y)
  have w (x) (hx : x ∈ S) : ∃ z ∈ Region X R y, z-x ∈ G := (mem_filter.mp hx).2
  choose! f hf hg using w
  refine card_le_card_of_injOn f (fun i hi => hf i hi) ?_
  intro i hi j hj e
  have hu := d.rep i (d.sub (mem_filter.mp hi).1)
  apply hu.unique ⟨(mem_filter.mp hi).1,by simp⟩
  refine ⟨(mem_filter.mp hj).1,?_⟩
  have t := hg i hi
  rw [e] at t
  simpa using G.sub_mem (hg j hj) t

lemma Domain.translate (d : Domain X F G) (hs : Sep X) (hx : x ∈ X)
    {z : E} (hz : z ∈ X) (hd : dist x z ≤ R) (a : Params) :
    ∃ y ∈ F, Linked X G R x y ∧ loss a X y = loss a X z := by
  obtain ⟨y,⟨hy,hg⟩,_⟩ := d.rep z hz
  let t := y-z
  have ht : t ∈ G := by simpa [t] using G.neg_mem hg
  have he : (fun u => u+t) '' X = X := by
    ext w
    constructor
    · rintro ⟨u,hu,rfl⟩; exact (d.shift _ ht _).mpr hu
    · intro hw
      exact ⟨w-t,(d.shift _ ht _).mp (by simpa using hw),sub_add_cancel _ _⟩
  refine ⟨y,hy,⟨x+t,?_,by simpa⟩,?_⟩
  · apply mem_insert.mpr
    by_cases e : x+t = y
    · exact .inl e
    right
    have b : dist (x+t) (z+t) ≤ R := by rwa [dist_add_right]
    exact (mem_near hs).mpr ⟨(d.shift _ ht _).mpr hx,e,by simpa [dist_comm y,t] using b⟩
  · unfold loss
    congr 1
    simpa [t] using sum_move hs hs _ (isometry_add_right t) he (U a) z

lemma tail_le (hs : Sep X) (x : E) : row P X x ≤ (near X x 1.86).card := by
  have sub : near X x 1.86 ⊆ near X x 2 := by
    intro y hy
    obtain ⟨hm,hn,hd⟩ := (mem_near hs).mp hy
    exact (mem_near hs).mpr ⟨hm,hn,by linarith⟩
  unfold row
  rw [← sum_subset sub (by
    intro y hy hn
    obtain ⟨hm,he,_⟩ := (mem_near hs).mp hy
    apply P_zero
    exact le_of_not_ge (fun u => hn ((mem_near hs).mpr ⟨hm,he,u⟩)))]
  simpa using (sum_le_sum (s := near X x 1.86) (fun y _ => (P_bounds (dist x y)).2))

lemma Domain.reorder (d : Domain X F G) (h : Slack a) (H : L12) (ha : Allowed (1-a.d) X)
    (R : ℝ) {K : ℕ} (b : ∀ y, (near X y R).card ≤ K) :
    (∑ x ∈ F, ∑ y ∈ F with Linked X G R x y, loss a X y) ≤
      ((K:ℝ)+1) * ∑ y ∈ F, loss a X y := by
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro y hy
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (loss_nn H h ha (d.sub hy))
  have l := (d.multiplicity R y).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (b y) 1))
  exact_mod_cast l

lemma total_charge (h : Slack a) (H : L12) (A : Layers) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X (F : Finset E), Allowed (1-a.d) X → (X = ↑F ∨ Cell X F) →
      (∑ x ∈ F, (row P X x-42)) ≤ M * ∑ x ∈ F, loss a X x := by
  obtain ⟨R,δ,hδ,u⟩ := uniform H A h
  obtain ⟨K,b⟩ := near_bound R
  obtain ⟨J,l⟩ := near_bound 1.86
  refine ⟨J/δ*((K:ℝ)+1),by positivity,fun X F ha hc => ?_⟩
  obtain ⟨G,d⟩ := domain_of hc
  have hs := h.sep ha
  have nn (y) (hy : y ∈ F) := loss_nn H h ha (d.sub hy)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.reorder h H ha R (b hs))
    (by positivity : 0 ≤ (J:ℝ)/δ))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  let S := F.filter (Linked X G R x)
  have n (y) (hy : y ∈ S) := nn y (mem_filter.mp hy).1
  have q := tail_le hs x
  by_cases hq : (near X x 1.86).card ≤ 42
  · have : ((near X x 1.86).card:ℝ) ≤ 42 := by exact_mod_cast hq
    exact le_trans (by linarith : row P X x - 42 ≤ 0) (mul_nonneg (by positivity) (sum_nonneg n))
  obtain ⟨z,hz,hd,hv⟩ := u X ha x (d.sub hx) (lt_of_not_ge hq)
  obtain ⟨y,hy,m,e⟩ := d.translate hs (d.sub hx) hz hd a
  have ge := hv.trans (e.ge.trans (single_le_sum n (show y ∈ S from mem_filter.mpr ⟨hy,m⟩)))
  have bound : ((near X x 1.86).card:ℝ) ≤ J := by exact_mod_cast l hs x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ge (by positivity : 0 ≤ (J:ℝ)/δ))
  rw [div_mul_cancel₀ _ hδ.ne']
  linarith

end Ground
