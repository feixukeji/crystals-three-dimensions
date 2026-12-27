import Ground.Comparison
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

open Finset
variable {a : Params} {X : Set E} {γ : ℝ} {x : E}

lemma plus_excess (H : L12) (h : Slack a) (hg : 0 < γ)
    (ha : Allowed (1-a.d) X) (hx : x ∈ X) :
    0 ≤ excess (plus a γ) 0 X x ∧
    (excess (plus a γ) 0 X x = 0 → loss a X x = 0 ∧ ∀ y ∈ X, dist x y ^2 ≠ 8/3) := by
  let f := fun y : E => γ * H₀ ((dist x y - 1.60)/0.12)
  have eq : excess (plus a γ) 0 X x = loss a X x + ∑ y ∈ near X x 2, f y := by
    simp only [excess,plus,loss,row,sum_add_distrib,f,mul_zero,sub_zero,sub_neg_eq_add]; rw [add_comm (12:ℝ),add_right_comm]
  have g (y) (_ : y ∈ near X x 2) : 0 ≤ f y := mul_nonneg hg.le (bump_nn _)
  have l := loss_nn H h ha hx
  have b := sum_nonneg g
  rw [eq]
  refine ⟨add_nonneg l b,fun he => ⟨by linarith,fun y hy hd => ?_⟩⟩
  have m : y ∈ near X x 2 := (mem_near (h.sep ha)).mpr
    ⟨hy,fun e => by norm_num [e] at hd,by nlinarith⟩
  have p : 0 < f y := mul_pos hg (bump_pos hd dist_nonneg)
  linarith [single_le_sum g m]

theorem groundPlus : PlusStatement := by
  intro H B a h γ hg
  suffices Result (1-a.d) (plus a γ) (-6-21*0) by simpa
  apply result_of_sum h (profile_plus h γ)
  · intro X F ha hc
    apply sum_nonneg
    intro x hx
    apply (plus_excess H h hg ha _).1
    rcases hc with rfl|c
    · exact hx
    · exact c.2.1 hx
  · intro X F ha c he
    have z := (sum_eq_zero_iff_of_nonneg fun x hx =>
      (plus_excess H h hg ha (c.2.1 hx)).1).mp he
    have all (x) (hx : x ∈ X) : loss a X x = 0 ∧ ∀ y ∈ X, dist x y ^2 ≠ 8/3 := by
      obtain ⟨y,hy,ey⟩ := c.shift (h.sep ha) hx
      apply (plus_excess H h hg ha hx).2
      unfold excess
      rw [ey]
      exact z y hy
    obtain ⟨hp,ht⟩ := loss_zero H h ha (fun x hx => (all x hx).1)
    obtain ⟨x,hx⟩ := c.1
    exact rigid H hp ht (cubic H B hp ht (fun y hy => (all y hy).2)) (c.2.1 hx)

lemma change_potential {η e : ℝ} {V W : ℝ → ℝ} (h : 0.98 < η)
    (hw : ∀ r, η < r → V r = W r) (g : Result η V e) : Result η W e := by
  have rows (Y : Set E) (ha : Allowed η Y) (y) (hy : y ∈ Y) : row W Y y = row V Y y := by
    have hs : Sep Y := fun _ hu _ hv hn => h.trans (ha hu hv hn)
    exact sum_congr rfl fun z hz => (hw _ (ha hy ((mem_near hs).mp hz).1
      ((mem_near hs).mp hz).2.1.symm)).symm
  have en (F : Finset E) (ha : Allowed η ↑F) : energy W F = energy V F := by
    unfold energy
    rw [sum_congr rfl (fun x hx => rows F ha x hx)]
  refine ⟨fun F ha => by rw [en F ha]; exact g.1 F ha,?_,?_⟩
  · intro Y F ha c
    unfold perParticle
    rw [sum_congr rfl (fun x hx => rows Y ha x (c.2.1 hx))]
    exact g.2.1 Y F ha c
  · obtain ⟨F,m,f,l,t⟩ := g.2.2
    exact ⟨F,m,f,l,by simp_rw [fun n => en (F n) (f n).2]; exact t⟩

theorem groundExplicit : ExplicitStatement := by
  intro H B
  have h := groundPlus H B ⟨1,0.00035,4⟩ (by norm_num [Slack]) 0.01 (by norm_num)
  rw [show 1-(Params.mk 1 0.00035 4).d = 0.99965 by norm_num] at h
  refine change_potential (by norm_num) (fun r hr => ?_) h
  simp only [plus,explicitV,U,Real.rpow_one,show (1:ℝ)+1 = 2 by norm_num,
    Real.rpow_two, show r-1+0.00035 = r-0.99965 by ring]
  have hne : r-0.99965 ≠ 0 := by linarith
  congr 1
  field_simp
  <;> ring

end Ground
