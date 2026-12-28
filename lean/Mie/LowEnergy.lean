import Mie.Balance
import Mie.Interior
import Mie.HCP

/-! The uniform energy estimate forces a sufficiently low-energy HCP to
have twelve almost-unit neighbours. No restriction on the initial aspect
ratio or on the overall scale is imposed. -/
noncomputable section
open scoped Classical
open Ground Finset
namespace Mie
variable {m n : ℝ} {x : Shape} {F : Finset E} {X : Set E}

def TwelveNear (n : ℝ) (X : Set E) : Prop :=
  ∃ T : Finset E, (T : Set E) ⊆ X ∧ T.card = 12 ∧ ∀ y ∈ T, |‖y‖-1| ≤ δ n

lemma Tiling.witness (t : Tiling X F) {k : ℕ} {j : Idx}
    (h : Good n (t.cut k) (t.shift j)) : TwelveNear n X := by
  let f (z : E) := z-t.shift j
  have hinj : Function.Injective f := by intro z w he; simpa [f] using he
  refine ⟨(first (t.cut k) (t.shift j)).image f,?_,by rw [card_image_of_injective _ hinj,h.1],?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (t.invariant j _).mp (by simpa [f] using t.sub k (first_mem.mp hz).1.2)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    simpa only [dist_comm (t.shift j) z,dist_eq_norm_sub,f] using h.2 z hz

lemma Tiling.missing (t : Tiling X F) (hz : 0 ∈ F) (hn : ¬ TwelveNear n X) (k : ℕ) :
    ((cube k).card : ℝ) ≤ ∑ y ∈ t.cut k, bad n (t.cut k) y := by
  rw [t.sum_cut]
  apply le_trans _ (single_le_sum (f := fun y => ∑ j ∈ cube k, bad n (t.cut k) (y+t.shift j))
    (fun y _ => sum_nonneg (fun _ _ => bad_nn _ _ _)) hz)
  have he (j : Idx) (_ : j ∈ cube k) : bad n (t.cut k) (0+t.shift j) = 1 := by
    rw [zero_add,bad,ite_eq_right (fun h => hn (t.witness h))]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]

lemma small_cell_low (H : L12) (s : Steep m n) (hc : Periodic X F)
    (hz : 0 ∈ F) (hcard : F.card ≤ 2) (he : perParticle m n X F ≤ -6) :
    Apart 0.99 X ∧ TwelveNear n X := by
  have hd : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hc.1.1
  have hu : (F.card:ℝ) ≤ 2 := by exact_mod_cast hcard
  have ha : Apart 0.99 X := by
    by_contra hn
    have hb : SeparatedBound m n (-6-3e-18) := fun S hs _ => close_bound H s S hs
    have h₁ := hb.strict s hc hn
    have h₂ : (1:ℝ) ≤ 2/F.card := (le_div_iff₀ hd).mpr (by simpa)
    linarith
  refine ⟨ha,?_⟩
  by_contra hn
  obtain ⟨t⟩ := hc.tiling
  have hl : -6-3e-18 + 1e-9 / F.card ≤ perParticle m n X F := by
    apply t.bulk_penalty s 0
    intro k _
    have h := ha.mono (t.sub k)
    have hb := sum_le_sum (s := t.cut k) (fun _ hp => siteBudget_floor H s h hp)
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hb
    have hh := sum_nonneg (s := t.cut k) (fun y _ => loss_nn s (t.cut k) y)
    rw [innerBox,Nat.sub_zero]
    linarith only [hb,hh,t.missing hz hn k,balance H s h,cube_pos k]
  have h₂ : (5e-10:ℝ) ≤ 1e-9/F.card := (le_div_iff₀ hd).mpr (by linarith)
  linarith

lemma crystal_low (H : L12) (s : Steep m n) (he : e m n x ≤ -6) :
    Apart 0.99 (P x) ∧ TwelveNear n (P x) := by
  have hc := P_periodic x
  exact small_cell_low H s hc (by simp)
    ((card_insert_le _ _).trans (by simp))
    (((self_congruent x).energy_eq hc m n).le.trans he)
end Mie
