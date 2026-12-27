import Ground.Charge
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

open Finset
variable {a : Params} {ε : ℝ} {X : Set E} {x : E}

lemma minus_excess (a : Params) (ε : ℝ) (X : Set E) (x : E) :
    excess (minus a ε) ε X x = loss a X x - ε*(row P X x-42) := by
  simp only [excess,minus,loss,row,sum_sub_distrib,← mul_sum]
  ring

lemma exact_count (A : Layers) (hp : Packing X) (ht : Twelve X) (hx : x ∈ X) :
    row P X x ≤ 42 ∧ (row P X x = 42 → ∀ y ∈ X, dist x y ^ 2 ≠ 8/3) := by
  obtain ⟨Q,h⟩ := plane_exists A hp ht hx
  obtain ⟨n,s⟩ := local_count h hp ht
  have b := tail_le hp.sep x
  refine ⟨b.trans ?_,fun e y hy d => ?_⟩
  · exact_mod_cast n
  · have k : ((near X x 1.86).card:ℝ) < 42 := by exact_mod_cast s y hy d
    linarith

lemma minus_rigid (H : L12) (B : Stars) (A : Layers) (h : Slack a) (he : 0 < ε)
    {F : Finset E} (ha : Allowed (1-a.d) X) (c : Cell X F)
    (hl : (∑ x ∈ F, loss a X x) = 0)
    (hz : (∑ x ∈ F, excess (minus a ε) ε X x) = 0) : Rigid X := by
  have k := (sum_eq_zero_iff_of_nonneg fun x hx => loss_nn H h ha (c.2.1 hx)).mp hl
  have z (x) (hx : x ∈ X) : loss a X x = 0 := by
    obtain ⟨y,hy,e⟩ := c.shift (h.sep ha) hx
    rw [loss,e]; exact k y hy
  obtain ⟨hp,ht⟩ := loss_zero H h ha z
  have nn (x) (hx : x ∈ F) : 0 ≤ excess (minus a ε) ε X x := by
    rw [minus_excess,k x hx,zero_sub]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos he.le
      (sub_nonpos.mpr (exact_count A hp ht (c.2.1 hx)).1))
  have b := (sum_eq_zero_iff_of_nonneg nn).mp hz
  obtain ⟨x,hx⟩ := c.1
  refine rigid H hp ht (cubic H B hp ht ?_) (c.2.1 hx)
  intro y hy
  apply (exact_count A hp ht hy).2
  obtain ⟨w,hw,ew⟩ := c.shift (h.sep ha) hy
  have g := b w hw
  rw [minus_excess,k w hw,zero_sub,neg_eq_zero,mul_eq_zero] at g
  rw [ew]
  exact sub_eq_zero.mp (g.resolve_left he.ne')

theorem groundMinus : MinusStatement := by
  intro H B A a h
  obtain ⟨M,hm,t⟩ := total_charge h H A
  refine ⟨1/(M+1),by positivity,fun ε he hu => ?_⟩
  have ub := (le_div_iff₀ (by positivity : 0 < M+1)).mp hu
  have bound (X : Set E) (F : Finset E) (ha : Allowed (1-a.d) X) (hc : X = ↑F ∨ Cell X F) :
      0 ≤ ∑ x ∈ F, loss a X x ∧ ε * (∑ x ∈ F, loss a X x) ≤
        ∑ x ∈ F, excess (minus a ε) ε X x := by
    obtain ⟨G,d⟩ := domain_of hc
    have nn := sum_nonneg (s := F) fun x hx => loss_nn H h ha (d.sub hx)
    refine ⟨nn,?_⟩
    simp only [minus_excess,sum_sub_distrib,← mul_sum]
    have u := mul_le_mul_of_nonneg_left (t X F ha hc) he.le
    rw [sum_sub_distrib] at u
    linarith only [u,mul_le_mul_of_nonneg_right ub nn]
  apply result_of_sum h (profile_minus h he)
  · intro X F ha hc
    have b := bound X F ha hc
    exact (mul_nonneg he.le b.1).trans b.2
  · intro X F ha c hz
    have b := bound X F ha (.inr c)
    apply minus_rigid H B A h he ha c _ hz
    exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; exact b.2.trans hz.le) he) b.1

end Ground
