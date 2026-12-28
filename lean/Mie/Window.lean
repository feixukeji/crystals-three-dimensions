import Mie.Moments

/-! For a fixed ideal displacement compare all the flags in one
window. The error threshold leaves enough room to invert a change
of origin across the entire window. -/
noncomputable section
open scoped Classical
open Ground (E Rotation)
open Ground.Star Finset Real
namespace Mie
open Mie.Star Hcp
set_option maxHeartbeats 1150000
variable {m n A Q t : ℝ} {F : Finset E} {p q : E} {U : Rotation}

def Ready (n A Q : ℝ) (F : Finset E) (p : E) (t : ℝ) :=
  Clear n F p (120*t) ∧ workMass n A Q F p (120*t)*t^6 ≤ 1e-26

def accuracy (n A Q : ℝ) (F : Finset E) (p : E) (t : ℝ) :=
  4e7*t^2*√(workMass n A Q F p (120*t))

lemma Ready.clear (hd : Ready n A Q F p t) (ht : 1 ≤ t) : Clear n F p 80 :=
  hd.1.restrict p (by rw [dist_self]; linarith)

lemma Ready.fine (hd : Ready n A Q F p t) (ht : 1 ≤ t) : accuracy n A Q F p t*t ≤ 0.000004 := by
  unfold accuracy
  apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (mass_nn _ _ _ _ _ _)]
  linarith only [hd.2]

lemma Ready.precise (hd : Ready n A Q F p t) (ht : 1 ≤ t) :
    accuracy n A Q F p t ≤ 0.000004 :=
  (le_mul_of_one_le_right (by unfold accuracy; positivity) ht).trans (hd.fine ht)

lemma Ready.star (_hd : Ready n A Q F p t) (ht : 1 ≤ t) :
    12000*√(workMass n A Q F p 2) ≤ accuracy n A Q F p t := by
  have h := sqrt_le_sqrt (mass_mono (n:=n) (A:=A) (Q:=Q) (F:=F)
    (show dist p p+2 ≤ 120*t by rw [dist_self]; linarith))
  unfold accuracy
  linarith only [h,sqrt_nonneg (workMass n A Q F p 2),
    mul_le_mul_of_nonneg_right (one_le_pow₀ ht (n:=2)) (sqrt_nonneg (workMass n A Q F p (120*t)))]

lemma Ready.chart (u : Ready n A Q F p t) (s : Steep m n) (h : BoxMin m n A Q)
    (ha : Apart 0.99 F) (hp : p ∈ F) (ht : 1 ≤ t) (f : Hex F p)
    (hf : f.Aligned (shape A Q) U (12000*√(workMass n A Q F p 2))) :
    Matched F p (shape A Q) U (6*t) (accuracy n A Q F p t) := by
  let k := ⌊40*t⌋₊
  let w := √(workMass n A Q F p (120*t))
  let ε := 12000*w
  have hw : 0 ≤ w := sqrt_nonneg _
  have he : 0 ≤ ε := by unfold ε; positivity
  have hk : (k:ℝ) ≤ 40*t := Nat.floor_le (by linarith)
  have hl : 6*t ≤ reach k := by
    have b : 40*t < (k:ℝ)+1 := Nat.lt_floor_add_one _
    unfold reach; linarith
  have hu : travel k ≤ 42*t := by unfold travel; linarith
  have r (q : E) (hq : dist p q ≤ travel k) :
      12000*√(workMass n A Q F q 2) ≤ ε :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mass_mono (by linarith))) (by norm_num)
  have hr : Region n F p (travel k) (shape A Q) ε := by
    refine ⟨u.1.restrict p (by rw [dist_self]; linarith),fun q hq g => ?_⟩
    obtain ⟨V,hV⟩ := mass_frame s h (mem_filter.mp hq).1
      (u.1.restrict q (by linarith [(mem_filter.mp hq).2])) g
    exact ⟨V,fun i => (hV i).trans (r q (mem_filter.mp hq).2)⟩
  have d : drift k ε ≤ accuracy n A Q F p t := by
    have h₁ : (k:ℝ)^2+18*k ≤ 3000*t^2 := by
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2]
    have b := mul_le_mul_of_nonneg_right h₁ he
    change ((k:ℝ)^2+18*k)*(12000*w) ≤ 4e7*t^2*w
    unfold ε at b
    linarith only [b,mul_nonneg (sq_nonneg t) hw]
  have hv : f.Aligned (shape A Q) U ε := fun i => (hf i).trans (r p (by rw [dist_self]; unfold travel; positivity))
  obtain ⟨b,c⟩ := Region.chart Ground.l12 s (small_box h.1) he k hr hp f U hv ha
    (d.trans_lt ((u.precise ht).trans_lt (by norm_num)))
  exact ⟨fun y hy e => (b y hy (e.trans hl)).imp fun _ b => ⟨b.1,b.2.trans d⟩,
    fun q hq e => (c q hq (e.trans hl)).imp fun _ c => ⟨c.1,c.2.trans d⟩⟩

end Mie
