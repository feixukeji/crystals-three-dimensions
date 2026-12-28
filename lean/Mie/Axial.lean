import Mie.Imports
import Mie.AxialStep
import Mie.Bond

noncomputable section
open Real Filter Topology
namespace Mie.Hcp
variable {m n A Q : ℝ}

def BoxMin (m n A Q : ℝ) := nearBox A Q ∧
  ∀ U V, nearBox U V → e m n (shape A Q) ≤ e m n (shape U V)

lemma shape_unit : shape 1 1 = 0 := by norm_num [shape,Prod.ext_iff]

lemma W_floor (s : Steep m n) (hl : 0.9999 ≤ A) (hu : A ≤ 1.0001) :
    60*(A-1)^2 ≤ 1 + W m n A := by
  have h₁ : 0.99 ≤ √A := by nlinarith [sq_sqrt (by linarith : 0 ≤ A),sqrt_nonneg A]
  have h₂ : √A ≤ 1.03 := by nlinarith [sq_sqrt (by linarith : 0 ≤ A)]
  rw [W_eq _ _ (by linarith)]
  apply le_trans _ (bond_loss s h₁ h₂).1
  have hh : (√A+1)^2 ≤ 10 := by nlinarith
  rw [show A-1 = (√A-1)*(√A+1) by nlinarith [sq_sqrt (by linarith : 0 ≤ A)],mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (√A-1))]

lemma BoxMin.inside (h : BoxMin m n A Q) (s : Steep m n) :
    0.9999 < A ∧ A < 1.0001 ∧ 0.9999 < Q ∧ Q < 1.0001 := by
  have he := h.2 _ _ ideal_box
  rw [shape_unit] at he
  have hb := energy_floor s h.1
  rw [firstSum] at hb
  obtain ⟨l,u,r,v⟩ := h.1
  have ht : 360*((A-1)^2+(Q-1)^2) < 1e-12 := by
    linarith only [W_floor s l u,W_floor s r v,hb,he,ideal_upper s]
  refine ⟨lt_of_le_of_ne l ?_,lt_of_le_of_ne u ?_,lt_of_le_of_ne r ?_,lt_of_le_of_ne v ?_⟩
  all_goals intro eq; first | subst A; nlinarith [sq_nonneg (Q-1)] | subst Q; nlinarith [sq_nonneg (A-1)]

lemma BoxMin.cost (h : BoxMin m n A Q) (s : Steep m n) {t : ℝ} (ht : 0 < t)
    (hn : nearBox (A+t) (Q-t)) :
    firstSum m n A Q ≤ firstSum m n (A+t) (Q-t) - unitSlope m n*t := by
  linarith only [axial_step s h.1 ht hn,h.2 _ _ hn]

lemma BoxMin.not_equal (h : BoxMin m n A A) (s : Steep m n) : False := by
  let f (t : ℝ) := firstSum m n (A+t) (A-t) - unitSlope m n*t
  obtain ⟨l,u,_⟩ := h.inside s
  have hf : IsLocalMin f 0 := by
    have h₁ : ∀ᶠ t : ℝ in 𝓝 0, 0.9999-A < t := lt_mem_nhds (by linarith)
    have h₂ : ∀ᶠ t : ℝ in 𝓝 0, t < 1.0001-A := gt_mem_nhds (by linarith)
    have h₃ : ∀ᶠ t : ℝ in 𝓝 0, A-1.0001 < t := lt_mem_nhds (by linarith)
    have h₄ : ∀ᶠ t : ℝ in 𝓝 0, t < A-0.9999 := gt_mem_nhds (by linarith)
    filter_upwards [h₁,h₂,h₃,h₄] with t h₁ h₂ h₃ h₄
    change f 0 ≤ f t
    simp only [f,add_zero,sub_zero,mul_zero]
    rcases lt_trichotomy 0 t with ht|ht|ht
    · exact h.cost s ht (by unfold nearBox; exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
    · simp [← ht]
    · have e := h.cost s (neg_pos.mpr ht)
        (by unfold nearBox; exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
      rw [← sub_eq_add_neg,sub_neg_eq_add] at e
      unfold firstSum at *
      linarith only [e,mul_neg_of_pos_of_neg (unit_pos s) ht]
  have hd : HasDerivAt f (-unitSlope m n) 0 := by
    have ha : 0 < A := by linarith
    have hp := (hasDerivAt_id' (0:ℝ)).const_add A
    have hm := (hasDerivAt_id' (0:ℝ)).const_sub A
    have dp := (slope_deriv m n (show 0 < A+0 by linarith)).comp 0 hp
    have dm := (slope_deriv m n (show 0 < A-0 by linarith)).comp 0 hm
    have d := ((dp.const_mul 6).add (dm.const_mul 6)).sub
      ((hasDerivAt_id' (0:ℝ)).const_mul (unitSlope m n))
    convert! d using 1
    simp
  exact (neg_ne_zero.mpr (unit_pos s).ne') (hf.hasDerivAt_eq_zero hd)

theorem BoxMin.axial (h : BoxMin m n A Q) (s : Steep m n) :
    b (shape A Q) < a (shape A Q) := by
  have hn : Q < A := by
    rcases lt_trichotomy Q A with hl|he|hu
    · exact hl
    · subst Q; exact (h.not_equal s).elim
    · have hv : nearBox (A+(Q-A)) (Q-(Q-A)) := by
        obtain ⟨_,_,_,_⟩ := h.1
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
      have hc := h.cost s (sub_pos.mpr hu) hv
      rw [add_sub_cancel,sub_sub_cancel] at hc
      unfold firstSum at hc
      linarith only [hc,mul_pos (unit_pos s) (sub_pos.mpr hu)]
  have hs := shape_sq h.1
  exact (sq_lt_sq₀ (b_pos _).le (a_pos _).le).mp (by linarith)
end Mie.Hcp
