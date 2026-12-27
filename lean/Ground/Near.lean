import Ground.Statement
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

variable {X : Set E} {x y : E} {R : ℝ}
abbrev Sep (X : Set E) := Allowed 0.98 X

lemma Packing.sep (h : Packing X) : Sep X :=
  fun _ hx _ hy hn => lt_of_lt_of_le (by norm_num) (h hx hy hn)

lemma capacity (R : ℝ) : ∃ K : ℕ, ∀ {X : Set E}, Sep X → ∀ x : E,
    ∀ B : Set E, B ⊆ X → (∀ y ∈ B, dist x y ≤ R) → B.Finite ∧ B.ncard ≤ K := by
  obtain ⟨T,_,hT,hc⟩ := (isCompact_closedBall (0:E) R).finite_cover_balls
    (by norm_num : (0:ℝ) < 0.4)
  refine ⟨T.ncard, ?_⟩
  intro X hs x B hb hr
  have h : ∀ y ∈ B, ∃ z ∈ T, dist (y-x) z < 0.4 := by
    intro y hy
    have hd : y-x ∈ Metric.closedBall (0:E) R := by
      simpa [Metric.mem_closedBall, dist_eq_norm_sub] using (show dist y x ≤ R from
        (dist_comm y x).le.trans (hr y hy))
    simpa [Set.mem_iUnion,Metric.mem_ball] using hc hd
  choose! f hf hg using h
  have hi : Set.InjOn f B := by
    intro y hy z hz he
    have d := hg y hy
    rw [he] at d
    by_contra hn
    have t := dist_triangle_right (y-x) (z-x) (f z)
    rw [dist_sub_right] at t
    linarith [hg z hz, hs (hb hy) (hb hz) hn]
  exact ⟨hT.of_injOn (fun y hy => hf y hy) hi, Set.ncard_le_ncard_of_injOn f
    (fun y hy => hf y hy) hi hT⟩

lemma near_fin (hs : Sep X) (x : E) (R : ℝ) :
    {y ∈ X | y ≠ x ∧ dist x y ≤ R}.Finite := by
  obtain ⟨_,h⟩ := capacity R
  exact (h hs x {y ∈ X | y ≠ x ∧ dist x y ≤ R} (fun _ hy => hy.1) (fun _ hy => hy.2.2)).1

lemma mem_near (hs : Sep X) : y ∈ near X x R ↔ y ∈ X ∧ y ≠ x ∧ dist x y ≤ R := by
  simp only [near, dif_pos (near_fin hs x R), Set.Finite.mem_toFinset, Set.mem_setOf_eq]

lemma near_bound (R : ℝ) : ∃ K : ℕ, ∀ {X : Set E}, Sep X → ∀ x, (near X x R).card ≤ K := by
  obtain ⟨K,h⟩ := capacity R
  refine ⟨K, fun {X} hs x => ?_⟩
  simpa using (h hs x ↑(near X x R) (fun _ hy => (mem_near hs |>.mp hy).1)
    (fun _ hy => (mem_near hs |>.mp hy).2.2)).2

lemma sum_move {Y : Set E} (hs : Sep X) (ht : Sep Y)
    (f : E → E) (hf : Isometry f) (he : f '' X = Y)
    (V : ℝ → ℝ) (x : E) : row V Y (f x) = row V X x := by
  have e : near Y (f x) 2 = (near X x 2).image f := by
    ext z
    rw [mem_near ht, ← he,Finset.mem_image]
    simp only [mem_near hs, Set.mem_image]
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,hn,hd⟩
      exact ⟨w,⟨hw,fun e => hn (congrArg _ e),by rwa [hf.dist_eq] at hd⟩,rfl⟩
    · rintro ⟨w,⟨hw,hn,hd⟩,rfl⟩
      exact ⟨⟨w,hw,rfl⟩,hf.injective.ne hn, by rwa [hf.dist_eq]⟩
  unfold row
  rw [e,Finset.sum_image hf.injective.injOn]
  simp [hf.dist_eq]

lemma Cell.shift {F : Finset E} (c : Cell X F) (hs : Sep X) (hx : x ∈ X) :
    ∃ y ∈ F, ∀ V, row V X x = row V X y := by
  obtain ⟨_,_,G,_,hg,ht⟩ := c
  obtain ⟨y,⟨hy,hg'⟩,_⟩ := ht x hx
  let t := x-y
  have he : (fun z => z+t) '' X = X := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hg _ hg' z).mpr hz
    · intro hw
      exact ⟨w-t,(hg _ hg' _).mp (by simpa [t] using hw),sub_add_cancel _ _⟩
  refine ⟨y,hy,fun V => ?_⟩
  simpa [t] using sum_move hs hs _ (isometry_add_right t) he V y

end Ground
