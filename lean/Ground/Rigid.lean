import Ground.Stars
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

variable {X : Set E} {x u v : E}

lemma Cubic.transfer (c : Cubic X) (hx : x ∈ X)
    (hu : x+u ∈ X) (hv : x+v ∈ X) (nu : ‖u‖ = 1) (nv : ‖v‖ = 1)
    (d : v = u ∨ ‖v-u‖ = 1) : x+u+v ∈ X := by
  rcases d with rfl|hd
  · simpa using c.opp hu (u := -v) (by simpa) (by simpa)
  have e : v-u- -u = v := by simp
  simpa [e] using c.diff hu (u := v-u) (v := -u)
    (by rw [add_assoc, add_sub_cancel]; exact hv)
    (by simpa) hd (by simpa) (by rw [e]; exact nv)

private def T : Finset Idx := {(1,0,0),(0,1,0),(0,0,1)}

private lemma tetra {i : Idx} (hi : i ∈ T) : q i = 1 ∧
    ∀ j ∈ T, j = i ∨ q (j-i) = 1 := by
  revert i; exact (by decide : ∀ i ∈ T, q i = 1 ∧ ∀ j ∈ T, j = i ∨ q (j-i) = 1)

lemma unit_q {i : Idx} (h : q i = 1) : ‖site i‖ = 1 := by
  have e := site_sq i
  rw [h,Int.cast_one] at e
  nlinarith [norm_nonneg (site i)]

private def Frame (X : Set E) (Q : Rotation) (x : E) :=
  x ∈ X ∧ ∀ i ∈ T, x+Q (site i) ∈ X

private lemma step (c : Cubic X) {Q : Rotation} (f : Frame X Q x)
    {i : Idx} (hi : i ∈ T) :
    Frame X Q (x+Q (site i)) ∧ Frame X Q (x-Q (site i)) := by
  have n (j) (hj : j ∈ T) : ‖Q (site j)‖ = 1 := by rw [Q.norm_map]; exact unit_q (tetra hj).1
  have d (j) (hj : j ∈ T) : Q (site j) = Q (site i) ∨ ‖Q (site j)-Q (site i)‖ = 1 := by
    rcases (tetra hi).2 j hj with rfl|h
    · exact Or.inl rfl
    · right; rw [← map_sub,Q.norm_map,← site_sub]; exact unit_q h
  have neg (j) (hj : j ∈ T) := c.opp f.1 (f.2 j hj) (n j hj)
  rw [sub_eq_add_neg]
  refine ⟨⟨f.2 i hi,fun j hj => c.transfer f.1 (f.2 i hi) (f.2 j hj)
    (n i hi) (n j hj) (d j hj)⟩,neg i hi,fun j hj => ?_⟩
  have h := c.transfer f.1 (neg i hi) (neg j hj) (by rw [norm_neg,n i hi])
    (by rw [norm_neg,n j hj]) (by
      rcases d j hj with he|he
      · rw [he]; exact Or.inl rfl
      · right; rw [neg_sub_neg, norm_sub_rev]; exact he)
  simpa using c.opp (neg i hi) h (by rw [norm_neg,n j hj])

lemma rigid (H : L12) (hp : Packing X) (ht : Twelve X) (hc : Cubic X)
    (hx : x ∈ X) : Rigid X := by
  obtain ⟨Q,hQ⟩ := hc x hx
  let f (i : Idx) := x+Q (site i)
  have f₀ : Frame X Q (f 0) := by
    simp only [f,site_zero,map_zero,add_zero]
    refine ⟨hx,fun i hi => ?_⟩
    have m : Q (site i) ∈ Contacts X x := by
      rw [hQ]
      exact ⟨_,⟨⟨i,rfl⟩,unit_q (tetra hi).1⟩,rfl⟩
    exact m.1
  have s {i j : Idx} (hi : Frame X Q (f i)) (hj : j ∈ T) :
      Frame X Q (f (i+j)) ∧ Frame X Q (f (i-j)) := by
    simpa only [f,site_add,site_sub,map_add,map_sub,add_assoc,add_sub_assoc]
      using step hc hi hj
  have all (i j k : ℤ) : Frame X Q (f (i,j,k)) := by
    induction i using Int.induction_on generalizing j k with
    | succ i ih => simpa using (s (ih j k) (show (1,0,0) ∈ T by decide)).1
    | pred i ih => simpa using (s (ih j k) (show (1,0,0) ∈ T by decide)).2
    | zero =>
      induction j using Int.induction_on generalizing k with
      | succ j ih => simpa using (s (ih k) (show (0,1,0) ∈ T by decide)).1
      | pred j ih => simpa using (s (ih k) (show (0,1,0) ∈ T by decide)).2
      | zero =>
        induction k using Int.induction_on with
        | zero => exact f₀
        | succ k ih => simpa using (s ih (show (0,0,1) ∈ T by decide)).1
        | pred k ih => simpa using (s ih (show (0,0,1) ∈ T by decide)).2
  have inc (n : Idx) : f n ∈ X := (all n.1 n.2.1 n.2.2).1
  have full (n : Idx) : x+Q (site n) ∈ X := inc n
  refine ⟨x,Q,Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨n,hn⟩ := approx_site (Q.symm (z-x))
    have d : dist z (f n) < 1.26 := by
      rw [← Q.isometry.dist_eq, Q.apply_symm_apply] at hn
      simpa [f,dist_eq_norm_sub,sub_add_eq_sub_sub] using hn
    by_cases he : z = f n
    · exact ⟨site n,⟨n,rfl⟩,he.symm⟩
    have hd := (gap H hp ht hz (inc n) he).resolve_right d.not_ge
    obtain ⟨F,hcard,hF⟩ := ht (f n) (inc n)
    let g := fun j : Idx => f (n+j)
    have eq : (shell 1).image g = F := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨_,hl,hu⟩ := Finset.mem_filter.mp hj
        rw [← Finset.mem_coe,hF]
        refine ⟨inc _,?_⟩
        simp [g,f,site_add,Q.isometry.dist_eq,unit_q (le_antisymm hu hl)]
      · have hg : Function.Injective g :=
          fun _ _ e => add_left_cancel (site_inj (Q.injective (add_left_cancel e)))
        rw [Finset.card_image_of_injective _ hg,card_shell.1,hcard]
    have m : z ∈ F := by rw [← Finset.mem_coe,hF]; exact ⟨hz,(dist_comm _ _).trans hd⟩
    rw [← eq] at m
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
    exact ⟨_,⟨n+j,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact full n

end Ground
