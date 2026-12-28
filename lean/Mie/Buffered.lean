import Mie.Mismatch
import Mie.Main

/-! A finite patch estimate with a single unit of observation margin.
The reference radius R can meet any number of crystal shells. -/
noncomputable section
open scoped Classical
open Ground (E)
open Finset
namespace Mie
open Mie.Star
set_option maxHeartbeats 950000

def BufferedGap (m n c : ℝ) (x : Shape) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ cost : Set E → ℝ,
    (∀ B, 0 ≤ cost B) ∧
    (∀ B, cost B = 0 → ∃ Q, Fits x R B Q) ∧
    ∀ F : Finset E, Apart 0.99 F →
      c * F.card + ∑ p ∈ F, cost (patch F p (R+1)) ≤ energy m n F

variable {m n c R : ℝ} {x : Shape} {X : Set E} {F : Finset E} {p : E}

lemma BufferedGap.separated (g : BufferedGap m n c x) : SeparatedBound m n c := by
  intro F _ ha
  obtain ⟨cost,hc,_,h⟩ := g 0 le_rfl
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => hc _)).trans (h F ha)

lemma fits_shrink {Q : Ground.Rotation} (h : Fits x R (patch X p (R+1)) Q) :
    Fits x R (patch X p R) Q := by
  apply (fits_iff _).mpr
  intro y hy
  simpa only [patch,Set.mem_ofPred_eq,Q.norm_map,show ‖y‖ ≤ R+1 by linarith,true_and] using h y hy

theorem BufferedGap.rigid (g : BufferedGap m n c x) (s : Steep m n) (hp : Periodic X F)
    (he : perParticle m n X F = c) : Congruent X x := by
  have ha := g.separated.equality_apart s hp he
  have ha98 : Apart 0.98 X := fun _ hy _ hz hn => le_trans (by norm_num : (0.98:ℝ) ≤ 0.99) (ha hy hz hn)
  obtain ⟨p,hp'⟩ := hp.1.1
  have hx : p ∈ X := hp.1.2.1 hp'
  obtain ⟨t⟩ := hp.tiling
  apply rigid_of_fits ha98 p
  intro R hR
  obtain ⟨cost,hc,hz,hg⟩ := g R hR
  obtain ⟨r,hr⟩ := t.contains (finite_ball ha98 p (show 0 ≤ R+1 by linarith)) (fun _ h => h.1)
  have hb : c + cost (patch X p (R+1)) / F.card ≤ perParticle m n X F := by
    apply t.bulk_penalty s r
    intro k hk
    apply le_trans _ (hg _ (ha.mono (t.sub k)))
    apply add_le_add le_rfl
    let f (i) := p + t.shift i
    have sub : (innerBox k r).image f ⊆ t.cut k := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact t.translate hk hi (hr ⟨hx,by simpa using (show 0 ≤ R+1 by linarith)⟩)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hc _))
    rw [sum_image (t.inject p).injOn]
    have ht (i) (hi : i ∈ innerBox k r) :
        cost (patch (t.cut k) (f i) (R+1)) = cost (patch X p (R+1)) :=
      congrArg cost (t.inner_patch hr hk hi)
    rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,mul_comm]
  have hf : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hp.1.1
  have t₁ : cost (patch X p (R+1)) / F.card ≤ 0 := by linarith
  obtain ⟨Q,hQ⟩ := hz _ (le_antisymm (((div_le_iff₀ hf).mp t₁).trans_eq (zero_mul _)) (hc _))
  exact ⟨Q,fits_shrink hQ⟩

theorem BufferedGap.equilibrium (g : BufferedGap m n (e m n x) x) (s : Steep m n) :
    Equilibrium m n x := by
  have hf := g.separated.finite s
  refine ⟨axis_of_finite s hf,hf,?_,attained s x⟩
  intro X F hp
  exact ⟨fun p _ => hp.summable s p,hf.periodic s hp,g.rigid s hp,
    fun h => h.energy_eq hp m n⟩

theorem of_buffered_estimate (h : ∀ m n, Steep m n → ∃ x, BufferedGap m n (e m n x) x) :
    Statement := by
  intro m n s
  obtain ⟨x,g⟩ := h m n s
  exact ⟨x,g.equilibrium s⟩

/-- A weight of at least one pays for a bad or cubic root. Elsewhere
its square root bounds the maximum error of the local rotated star. -/
def Controls (n : ℝ) (F : Finset E) (x : Shape) (w : E → ℝ) :=
  (∀ p, 0 ≤ w p) ∧ ∀ p ∈ F, w p < 1 →
    Good n F p ∧ cubic n F p = 0 ∧ ∀ f : Hex F p, ∃ Q, f.Aligned x Q (Real.sqrt (w p))

def FrameBound (m n c : ℝ) (x : Shape) :=
  ∃ η : ℝ, 0 < η ∧ ∀ F : Finset E, Apart 0.99 F → ∃ w, Controls n F x w ∧
    c * F.card + η * ∑ p ∈ F, w p ≤ energy m n F

variable {w : E → ℝ}
def mass (w : E → ℝ) (F : Finset E) (p : E) (k : ℕ) :=
  ∑ q ∈ around F p (travel k + 17), w q

lemma Controls.region (h : Controls n F x w) (p : E) (k : ℕ) (hu : mass w F p k < 1) :
    Region n F p (travel k) x (Real.sqrt (mass w F p k)) := by
  have hq (q) (hq : q ∈ around F p (travel k+17)) :=
    h.2 q (mem_filter.mp hq).1 ((single_le_sum (fun y _ => h.1 y) hq).trans_lt hu)
  refine ⟨⟨fun q hy => (hq q hy).1,fun q hy => (hq q hy).2.1⟩,?_⟩
  intro q hy f
  have hm : q ∈ around F p (travel k+17) :=
    mem_filter.mpr ⟨(mem_filter.mp hy).1,by linarith [(mem_filter.mp hy).2]⟩
  obtain ⟨Q,hQ⟩ := (hq q hm).2.2 f
  exact ⟨Q,fun i => (hQ i).trans (Real.sqrt_le_sqrt (single_le_sum (fun y _ => h.1 y) hm))⟩

def factor (k : ℕ) := (1+12*((k:ℝ)^2+18*k))^2

theorem Controls.price (H : Ground.L12) (s : Steep m n) (hx : SmallShape x)
    (h : Controls n F x w) (ha : Apart 0.99 F) (hp : p ∈ F) (k : ℕ) (hr : R ≤ reach k) :
    mismatch x R (patch F p (R+1)) ^ 2 ≤ factor k * mass w F p k := by
  let e := Real.sqrt (mass w F p k)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have ee : e^2 = mass w F p k := Real.sq_sqrt (sum_nonneg fun _ _ => h.1 _)
  have hu := mismatch_le (admissible_one x R (patch F p (R+1)))
  rw [factor,← ee,← mul_pow]
  apply pow_le_pow_left₀ (mismatch_nn _ _ _)
  rw [add_mul,one_mul,mul_assoc,← drift]
  have dn := drift_nn k he
  by_cases ht : mass w F p k < 1
  · by_cases hl : drift k e < 0.09
    · have reg := h.region p k ht
      obtain ⟨f,hf⟩ := reg.1.fan (by unfold travel; linarith [Nat.cast_nonneg (α := ℝ) k]) H s hp
      let g : Hex F p := ⟨f,hf⟩
      obtain ⟨Q,hQ⟩ := reg.2 _ (mem_filter.mpr ⟨hp,by rw [dist_self]; unfold travel; positivity⟩) g
      have hm := reg.chart H s hx he k hp g Q hQ ha hl
      have had : drift k e ∈ admissible x R (patch F p (R+1)) :=
        ⟨dn,.inr ⟨patch_finite _ _ _,Q,hm.test hr (by linarith)⟩⟩
      linarith only [he,dn,mismatch_le had]
    · linarith
  · have h₁ : 1 ≤ e := by nlinarith
    linarith

theorem FrameBound.buffered (h : FrameBound m n c x) (H : Ground.L12)
    (s : Steep m n) (hx : SmallShape x) : BufferedGap m n c x := by
  obtain ⟨η,hη,h⟩ := h
  intro R hR
  obtain ⟨k,hk⟩ := exists_nat_gt (R/0.15)
  have hr : R ≤ reach k := by unfold reach; linarith [(div_lt_iff₀ (by norm_num : (0:ℝ) < 0.15)).mp hk]
  let r := travel k + 17
  let b := (0.99+2*r)^3 / 0.99^3
  have hr' : 0 ≤ r := by unfold r travel; positivity
  have hb : 0 < b := by unfold b; positivity
  have hf : 0 < factor k := by unfold factor; positivity
  let t := η/(factor k*b)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨fun B => t*mismatch x R B ^ 2,fun _ => by positivity,?_,?_⟩
  · intro B hz
    exact mismatch_zero hx hR (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left ht.ne'))
  intro F ha
  obtain ⟨w,hc,hw⟩ := h F ha
  apply le_trans _ hw
  apply add_le_add le_rfl
  have hm : ∑ p ∈ F, mass w F p k ≤ b * ∑ p ∈ F, w p :=
    reorder hc.1 (fun p => (le_div_iff₀ (by norm_num : (0:ℝ) < 0.99^3)).mpr (around_bound ha p hr'))
  have hu := sum_le_sum (s := F) (fun p hp => hc.price H s hx ha hp k hr)
  rw [← mul_sum] at hu ⊢
  apply le_trans (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left hm hf.le)) ht.le)
  exact le_of_eq (by unfold t; field_simp)
end Mie
