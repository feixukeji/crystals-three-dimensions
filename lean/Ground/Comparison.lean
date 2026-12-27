import Ground.Bulk
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

open Finset
variable {a : Params} {V : ℝ → ℝ} {ε : ℝ}

lemma block_allowed (h : Slack a) (n) : Allowed (1-a.d) ↑(block n) :=
  fun _ hx _ hy hn => lt_of_lt_of_le (by linarith [h.d])
    (Λ_pack (block_sub _ hx) (block_sub _ hy) hn)

lemma block_upper (v : Profile V ε) (n : ℕ) :
    energy V (block (n+2)) ≤ (-6-21*ε) * (block n).card := by
  have hs := (show Packing ↑(block (n+2)) from Λ_pack.mono (block_sub _)).sep
  have s := block_mono (show n ≤ n+2 by omega)
  have hi (x) (hx : x ∈ block n) : row V (block (n+2)) x = -12-42*ε := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    apply v.bulk _ _ (block_sub _)
    intro j hj
    have t := (mem_filter.mp hj).1
    rw [mem_coe,block_mem,mem_cube]
    rw [mem_cube] at hm t
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  have hn (x) (hx : x ∈ block (n+2)) (_ : x ∉ block n) : row V (block (n+2)) x ≤ 0 := by
    apply sum_nonpos
    intro y hy
    obtain ⟨hy',hne,_⟩ := (mem_near hs).mp hy
    exact v.nonpos (block_sub _ hx) (block_sub _ hy') hne
  have b := sum_le_sum_of_subset_of_nonpos s hn
  rw [sum_congr rfl hi,sum_const,nsmul_eq_mul] at b
  unfold energy
  linarith

lemma cube_ratio : Tendsto (fun n : ℕ => ((block n).card:ℝ) / (block (n+2)).card)
    atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 2*(n:ℝ)+5) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have t := (tendsto_const_nhds (x := (4:ℝ))).div_atTop h
  convert ((tendsto_const_nhds (x := (1:ℝ))).sub t).pow 3 using 1
  · ext n; rw [block_card,block_card]; push_cast
    rw [show 2*((n:ℝ)+2)+1 = 2*n+5 by ring,← div_pow]
    congr 1
    field_simp
    <;> ring
  · norm_num

lemma attained (h : Slack a) (v : Profile V ε)
    (b : FiniteBound (1-a.d) V (-6-21*ε)) : Attained (1-a.d) V (-6-21*ε) := by
  refine ⟨fun n => block (n+2), fun i j hij => block_mono (Nat.add_le_add_right hij _),
    fun n => ⟨block_nonempty _,block_allowed h _⟩,?_,?_⟩
  · apply Set.Subset.antisymm (Set.iUnion_subset fun _ => block_sub _)
    rintro _ ⟨⟨i,j,k⟩,rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i.natAbs+j.natAbs+k.natAbs,block_mem.mpr ?_⟩
    rw [mem_cube]; dsimp; omega
  · have upper := (tendsto_const_nhds (x := -6-21*ε)).mul cube_ratio
    rw [mul_one] at upper
    have p (n : ℕ) : (0:ℝ) < (block (n+2)).card := by
      exact_mod_cast card_pos.mpr (block_nonempty _)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    · exact fun n => (le_div_iff₀ (p n)).mpr (b _ (block_allowed h _))
    · intro n
      dsimp
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (block_upper v n) (p n).le

def excess (V : ℝ → ℝ) (ε : ℝ) (X : Set E) (x : E) := row V X x - (-12-42*ε)
def SumBound (a : Params) (V : ℝ → ℝ) (ε : ℝ) :=
  ∀ (X : Set E) (F : Finset E), Allowed (1-a.d) X → (X = ↑F ∨ Cell X F) →
    0 ≤ ∑ x ∈ F, excess V ε X x

lemma result_of_sum (h : Slack a) (v : Profile V ε) (b : SumBound a V ε)
    (he : ∀ X F, Allowed (1-a.d) X → Cell X F →
      (∑ x ∈ F, excess V ε X x) = 0 → Rigid X) :
    Result (1-a.d) V (-6-21*ε) := by
  have fb : FiniteBound (1-a.d) V (-6-21*ε) := by
    intro F ha
    have u := b _ F ha (Or.inl rfl)
    simp only [excess,sum_sub_distrib,sum_const,nsmul_eq_mul] at u
    unfold energy; linarith
  refine ⟨fb,?_,attained h v fb⟩
  intro X F ha c
  have p : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr c.1
  have u := b X F ha (Or.inr c)
  simp only [excess,sum_sub_distrib,sum_const,nsmul_eq_mul] at u
  rw [perParticle,le_div_iff₀ p,div_eq_iff p.ne']
  refine ⟨by linarith,fun eq => he X F ha c ?_,fun e => ?_⟩
  · simp only [excess,sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith
  · rw [sum_congr rfl (fun x hx => v.rigid_row (h.sep ha) e x (c.2.1 hx)),
      sum_const,nsmul_eq_mul]
    ring

end Ground
