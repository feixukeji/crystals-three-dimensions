import Ground.Rigid
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

open Finset
variable {a : Params} {ε : ℝ} {V : ℝ → ℝ}

structure Profile (V : ℝ → ℝ) (ε : ℝ) : Prop where
  pos : 0 ≤ ε
  eval : ∀ r : ℝ, ∀ k : ℤ, 0 ≤ r → 1 ≤ k → r^2 = k →
    V r = (if k = 1 then -1 else 0) - (if k ≤ 3 then ε else 0)

lemma eval_U (h : Slack a) {r : ℝ} {k : ℤ} (hr : 0 ≤ r) (hk : 1 ≤ k) (e : r^2 = k) :
    U a r = if k = 1 then -1 else 0 := by
  split
  · subst k; norm_num at e
    rw [show r = 1 by rcases e with e|e <;> linarith,U_unit h]
  · have b : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    exact U_far h (le_trans h.hr.2.le (by nlinarith))

lemma profile_plus (h : Slack a) (γ : ℝ) : Profile (plus a γ) 0 := by
  refine ⟨le_rfl,fun r k hr hk e => ?_⟩
  have h' : r^2 ≤ 2 ∨ 3 ≤ r^2 := by
    rw [e]
    exact_mod_cast (show k ≤ 2 ∨ 3 ≤ k by omega)
  simp [plus,eval_U h hr hk e,bump_zero h' hr]

lemma profile_minus (h : Slack a) (he : 0 < ε) : Profile (minus a ε) ε := by
  refine ⟨he.le,fun r k hr hk e => ?_⟩
  rw [minus,eval_U h hr hk e]
  by_cases hc : k ≤ 3
  · have hk' : (k:ℝ) ≤ 3 := by exact_mod_cast hc
    rw [if_pos hc,P_one (by nlinarith),mul_one]
  · have hk' : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    rw [if_neg hc,P_zero (by nlinarith),mul_zero]

def block (n : ℕ) : Finset E := (cube n).image site

lemma block_mem {n : ℕ} {m : Idx} : site m ∈ block n ↔ m ∈ cube n :=
  by simp [block,site_inj.eq_iff]

lemma block_sub (n : ℕ) : ↑(block n) ⊆ Λ := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨_,rfl⟩

lemma block_nonempty (n : ℕ) : (block n).Nonempty :=
  ⟨site 0,block_mem.mpr (by simp [mem_cube])⟩

lemma block_mono : Monotone block := by
  intro i j hij
  apply image_mono
  intro m hm
  rw [mem_cube] at hm ⊢
  omega

lemma block_card (n : ℕ) : ((block n).card : ℝ) = (2*n+1:ℝ)^3 := by
  simp only [block,card_image_of_injective _ site_inj,cube,card_product,Int.card_Icc]
  rw [show ((n:ℤ)+1- -n).toNat = 2*n+1 by omega]
  push_cast
  ring

lemma dist_site (m n : Idx) : dist (site m) (site n) ^ 2 = q (n-m) := by
  rw [dist_comm,dist_eq_norm_sub,← site_sub,site_sq]

lemma Profile.nonpos (v : Profile V ε) {x y : E} (hx : x ∈ Λ) (hy : y ∈ Λ) (hn : y ≠ x) :
    V (dist x y) ≤ 0 := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  rw [v.eval _ _ dist_nonneg (q_pos _ (sub_ne_zero.mpr (fun e => hn (congrArg _ e))))
    (dist_site m n)]
  split_ifs <;> linarith [v.pos]

lemma Profile.bulk (v : Profile V ε) (m : Idx) (X : Set E) (h : X ⊆ Λ)
    (hc : ∀ j ∈ shell 3, site (m+j) ∈ X) :
    row V X (site m) = -12-42*ε := by
  let f (j) := site (m+j)
  have hf : Function.Injective f := fun _ _ e => add_left_cancel (site_inj e)
  have hs := (show Packing X from Λ_pack.mono h).sep
  have d (j) : dist (site m) (f j)^2 = q j := by rw [show f j = site (m+j) from rfl,dist_site,add_sub_cancel_left]
  have sub : (shell 3).image f ⊆ near X (site m) 2 := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hj
    have l : (1:ℝ) ≤ q j := by exact_mod_cast hl
    have u : (q j:ℝ) ≤ 3 := by exact_mod_cast hu
    rw [mem_near hs]
    refine ⟨hc j hj,fun he => ?_, by nlinarith [d j]⟩
    have t := d j
    rw [he,dist_self] at t; linarith
  unfold row
  rw [← sum_subset sub (by
    intro y hy hn
    obtain ⟨hy',hne,_⟩ := (mem_near hs).mp hy
    obtain ⟨n,rfl⟩ := h hy'
    have hl := q_pos (n-m) (sub_ne_zero.mpr fun e => hne (congrArg _ e))
    have hu : ¬ q (n-m) ≤ 3 := fun hu => hn (mem_image.mpr
      ⟨n-m,mem_filter.mpr ⟨in_cube _ hu,hl,hu⟩,by simp [f]⟩)
    rw [v.eval _ _ dist_nonneg hl (dist_site m n),if_neg (by omega),if_neg hu,sub_zero]),
    sum_image hf.injOn]
  have sh : ((shell 3).filter (fun j => q j = 1)) = shell 1 := by
    ext j
    simp only [shell,mem_filter]; grind
  calc
    _ = ∑ j ∈ shell 3, ((if q j = 1 then (-1:ℝ) else 0) - ε) := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨_,hl,hu⟩ := mem_filter.mp hj
      rw [v.eval _ _ dist_nonneg hl (d j),if_pos hu]
    _ = _ := by
      rw [sum_sub_distrib,← sum_filter,sh,sum_const,sum_const,card_shell.1,card_shell.2]
      simp
      <;> ring

lemma Profile.rigid_row (v : Profile V ε) {X : Set E} (hs : Sep X) (h : Rigid X)
    (x) (hx : x ∈ X) : row V X x = -12-42*ε := by
  obtain ⟨t,Q,e⟩ := h
  rw [e] at hx
  obtain ⟨_,⟨m,rfl⟩,rfl⟩ := hx
  exact (sum_move Λ_pack.sep hs _ ((isometry_add_left t).comp Q.isometry) e.symm V
    (site m)).trans (v.bulk m Λ Set.Subset.rfl (fun j _ => ⟨_,rfl⟩))

end Ground
