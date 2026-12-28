import Mie.Statement

noncomputable section
open scoped Classical
open Ground
namespace Mie

set_option maxHeartbeats 650000
variable {x : Shape} {p q : E}

lemma a_pos (x : Shape) : 0 < a x := Real.exp_pos _
lemma b_pos (x : Shape) : 0 < b x := Real.exp_pos _
lemma h_pos : 0 < h := by unfold h; positivity

def lat (x : Shape) : AddSubgroup E where
  carrier := L x
  zero_mem' := ⟨0,0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨i,j,k,rfl⟩ ⟨i',j',k',rfl⟩
    exact ⟨i+i',j+j',k+k',by simp only [add_smul]; abel⟩
  neg_mem' := by
    rintro _ ⟨i,j,k,rfl⟩
    exact ⟨-i,-j,-k,by simp only [neg_smul]; abel⟩

lemma span_lat (x : Shape) : Submodule.span ℝ (lat x : Set E) = ⊤ := by
  let W := Submodule.span ℝ (lat x : Set E)
  have hu : u x ∈ W := Submodule.subset_span
    (show u x ∈ (lat x : Set E) from ⟨1,0,0,by simp⟩)
  have hv : v x ∈ W := Submodule.subset_span
    (show v x ∈ (lat x : Set E) from ⟨0,1,0,by simp⟩)
  have hw : w x ∈ W := Submodule.subset_span
    (show w x ∈ (lat x : Set E) from ⟨0,0,1,by simp⟩)
  rw [Submodule.eq_top_iff']
  intro p
  let j := 2*p 1/(a x * Real.sqrt 3)
  let k := p 2 / (2*h*b x)
  let i := p 0 / a x - j/2
  have e : p = i • u x + j • v x + k • w x := by
    have ha := (a_pos x).ne'
    have hb := (b_pos x).ne'
    have hh := h_pos.ne'
    have hr : Real.sqrt 3 ≠ 0 := by positivity
    ext l
    fin_cases l <;> simp [i,j,k,u,v,w] <;> field_simp; ring
  rw [e]
  exact W.add_mem (W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hv)) (W.smul_mem _ hw)

def node (x : Shape) (i j k : ℤ) := i • u x + j • v x + k • w x

lemma node_sq (x : Shape) (i j k : ℤ) :
    ‖node x i j k‖^2 = a x ^ 2 * ((i:ℝ)^2 + i*j + (j:ℝ)^2) + 8/3 * b x ^ 2 * k^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [node,u,v,w,h,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,← Int.cast_smul_eq_zsmul ℝ]
  ring_nf
  norm_num
  ring

lemma offset_sq (x : Shape) (i j k : ℤ) :
    ‖d x + node x i j k‖^2 =
    a x ^ 2 * ((i:ℝ)^2 + i*j + (j:ℝ)^2 + i + j + 1/3) +
      2/3 * b x ^ 2 * (2*(k:ℝ)+1)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [node,d,u,v,w,h,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,← Int.cast_smul_eq_zsmul ℝ]
  ring_nf
  norm_num
  ring

lemma lat_norm (hp : p ∈ lat x) (ne : p ≠ 0) : min (a x) (b x) ≤ ‖p‖ := by
  obtain ⟨i,j,k,rfl⟩ := hp
  apply (sq_le_sq₀ (le_min (a_pos x).le (b_pos x).le) (norm_nonneg _)).mp
  rw [show i • u x + j • v x + k • w x = node x i j k from rfl,node_sq]
  have h₁ : 0 ≤ (i:ℝ)^2 + i*j + (j:ℝ)^2 := by nlinarith [sq_nonneg ((i:ℝ)+j)]
  by_cases hk : k = 0
  · subst k
    have ht : 1 ≤ i^2+i*j+j^2 := by
      by_contra! he
      have hm : i^2+i*j+j^2 ≤ 0 := by omega
      have h₀ := sq_nonneg (i+j)
      have hi : i = 0 := by nlinarith [sq_nonneg i,sq_nonneg j]
      have hj : j = 0 := by nlinarith [sq_nonneg i,sq_nonneg j]
      simp [hi,hj] at ne
    have h₂ : 1 ≤ (i:ℝ)^2 + i*j + (j:ℝ)^2 := by exact_mod_cast ht
    apply (pow_le_pow_left₀ (le_min (a_pos x).le (b_pos x).le) (min_le_left _ _) 2).trans
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (a x))]
  · have h₂ : (1:ℝ) ≤ (k:ℝ)^2 := by
      exact_mod_cast (show 1 ≤ k^2 from by
        have : 0 < k^2 := sq_pos_of_ne_zero hk
        omega)
    apply (pow_le_pow_left₀ (le_min (a_pos x).le (b_pos x).le) (min_le_right _ _) 2).trans
    nlinarith [mul_nonneg (sq_nonneg (a x)) h₁,
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg (b x))]

lemma offset_norm (hp : p ∈ lat x) : min (a x) (b x) ≤ ‖d x + p‖ := by
  obtain ⟨i,j,k,rfl⟩ := hp
  have ht : 0 ≤ i^2+i*j+j^2+i+j := by
    by_contra! he
    have hm : i^2+i*j+j^2+i+j ≤ -1 := by omega
    nlinarith [sq_nonneg (i+j+1),sq_nonneg i,sq_nonneg j]
  have h₁ : 0 ≤ (i:ℝ)^2 + i*j + (j:ℝ)^2 + i + j := by exact_mod_cast ht
  have h₂ : (1:ℝ) ≤ (2*(k:ℝ)+1)^2 := by
    exact_mod_cast (show 1 ≤ (2*k+1)^2 from by
      have : 0 < (2*k+1)^2 := sq_pos_of_ne_zero (by omega)
      omega)
  have hm := le_min (a_pos x).le (b_pos x).le
  apply (sq_le_sq₀ hm (norm_nonneg _)).mp
  rw [show i • u x + j • v x + k • w x = node x i j k from rfl,offset_sq]
  nlinarith [pow_le_pow_left₀ hm (min_le_left _ _) 2,pow_le_pow_left₀ hm (min_le_right _ _) 2,
    mul_nonneg (sq_nonneg (a x)) h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (b x))]

lemma offset_out (x : Shape) : d x ∉ lat x := by
  intro hd
  have t := offset_norm ((lat x).neg_mem hd)
  simp only [add_neg_cancel,norm_zero] at t
  exact (lt_min (a_pos x) (b_pos x)).not_ge t

lemma P_mem : p ∈ P x ↔ p ∈ lat x ∨ p-d x ∈ lat x := by
  change p ∈ lat x ∨ (∃ y ∈ lat x, d x + y = p) ↔ _
  exact or_congr_right ⟨by rintro ⟨y,hy,rfl⟩; simpa,fun h => ⟨_,h,by abel⟩⟩

lemma P_dist (hp : p ∈ P x) (hq : q ∈ P x) (hne : p ≠ q) :
    min (a x) (b x) ≤ dist p q := by
  rcases P_mem.mp hp with hp|hp <;> rcases P_mem.mp hq with hq|hq
  · rw [dist_eq_norm_sub]; exact lat_norm ((lat x).sub_mem hp hq) (sub_ne_zero.mpr hne)
  · rw [dist_comm,dist_eq_norm_sub,show q-p = d x + (q-d x-p) by abel]
    exact offset_norm ((lat x).sub_mem hq hp)
  · rw [dist_eq_norm_sub,show p-q = d x + (p-d x-q) by abel]
    exact offset_norm ((lat x).sub_mem hp hq)
  · rw [dist_eq_norm_sub]
    exact lat_norm (by simpa using (lat x).sub_mem hp hq) (sub_ne_zero.mpr hne)

end Mie
