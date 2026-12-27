import Ground.Near
import Ground.Well
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

open Finset
variable {a : Params} {X : Set E} {x : E}

lemma Slack.sep (h : Slack a) (ha : Allowed (1-a.d) X) : Sep X :=
  fun _ hx _ hy hn => h.core.trans (ha hx hy hn)

lemma weighted (H : L12) (x : E) {b : ℝ} (hb : 0 < b) (F : Finset E)
    (hs : (F : Set E).Pairwise (fun y z => b ≤ dist y z))
    (hr : ∀ y ∈ F, b ≤ dist x y ∧ dist x y ≤ 1.26*b) :
    ∑ y ∈ F, (1.26*b-dist x y) ≤ 12*(0.26*b) := by
  let f := fun y : E => b⁻¹ • (y-x)
  have hf (y z : E) : dist (f y) (f z) = dist y z / b := by
    simp [f, dist_smul₀, Real.norm_eq_abs,abs_of_pos hb,div_eq_inv_mul]
  have hi : Function.Injective f := by
    intro y z e
    have d := hf y z
    rw [e,dist_self] at d
    exact dist_eq_zero.mp ((div_eq_zero_iff.mp d.symm).resolve_right hb.ne')
  have nf (y : E) : ‖f y‖ = dist x y / b := by
    simpa [f,dist_comm x y] using hf y x
  have hp : Packing ↑(F.image f) := by
    intro u hu v hv hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    rw [hf, le_div_iff₀ hb, one_mul]
    exact hs hy hz (fun e => hn (congrArg _ e))
  have h := H _ hp (by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    rw [nf,le_div_iff₀ hb,div_le_iff₀ hb,one_mul]
    exact hr y hy)
  rw [sum_image hi.injOn] at h
  apply (div_le_iff₀ (by positivity : 0 < 0.26*b)).mp
  rw [sum_div]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro y _
  rw [nf]
  field_simp

def bonds (a : Params) (X : Set E) (x : E) :=
  (near X x 2).filter (fun y => dist x y < rad a)

def loss (a : Params) (X : Set E) (x : E) := 12 + row (U a) X x

lemma loss_eq (h : Slack a) : loss a X x = 12 + ∑ y ∈ bonds a X x, U a (dist x y) := by
  unfold loss row bonds
  congr 1
  exact (sum_subset (filter_subset _ _) fun y hy hn =>
    U_far h (le_of_not_gt fun ht => hn (mem_filter.mpr ⟨hy,ht⟩))).symm

lemma mem_bonds (h : Slack a) (ha : Allowed (1-a.d) X) {y : E} :
    y ∈ bonds a X x ↔ y ∈ X ∧ y ≠ x ∧ dist x y < rad a := by
  rw [bonds,mem_filter,mem_near (h.sep ha)]
  exact ⟨fun ⟨⟨hy,hn,_⟩,hd⟩ => ⟨hy,hn,hd⟩,
    fun ⟨hy,hn,hd⟩ => ⟨⟨hy,hn,by linarith [h.hr.2]⟩,hd⟩⟩

lemma crowded (H : L12) (h : Slack a) (ha : Allowed (1-a.d) X) (hx : x ∈ X)
    (hk : 13 ≤ (bonds a X x).card) : σ a ≤ loss a X x := by
  let F := bonds a X x
  have hm (y) (hy : y ∈ F) := (mem_bonds h ha).mp hy
  have H' := weighted H x (show 0 < 1-a.d by linarith [h.core]) F
    (fun y hy z hz hn => (ha (hm y hy).1 (hm z hz).1 hn).le) (fun y hy =>
      ⟨(ha hx (hm y hy).1 (hm y hy).2.1.symm).le,(hm y hy).2.2.le.trans h.small.2.le⟩)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at H'
  have hl := sum_le_sum (s := F) (fun y hy =>
    U_linear h (ha hx (hm y hy).1 (hm y hy).2.1.symm) (hm y hy).2.2)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at hl
  have k : (13:ℝ) ≤ F.card := by exact_mod_cast hk
  rw [loss_eq h]
  change σ a ≤ 12 + ∑ y ∈ F, U a (dist x y)
  have j := mul_nonneg (sub_nonneg.mpr k) (mul_pos (mul_pos h.s h.d)
    (show 0 < 1+1/a.p from add_pos one_pos (one_div_pos.mpr h.p))).le
  have l := mul_nonneg (sub_nonneg.mpr k) h.sig.le
  unfold σ at *
  simp only [div_eq_mul_inv] at hl j l ⊢
  linarith only [hl,mul_le_mul_of_nonneg_left H' h.s.le, j,l]

lemma loss_split (h : Slack a) : loss a X x = 12 - (bonds a X x).card +
    ∑ y ∈ bonds a X x, (U a (dist x y)+1) := by
  rw [loss_eq h,sum_add_distrib,sum_const,nsmul_eq_mul]
  ring

lemma cost_nn (h : Slack a) (ha : Allowed (1-a.d) X) (hx : x ∈ X)
    (y : E) (hy : y ∈ bonds a X x) : 0 ≤ U a (dist x y)+1 := by
  obtain ⟨hy',hn,hu⟩ := (mem_bonds h ha).mp hy
  linarith [U_ge h (ha hx hy' hn.symm) (by linarith [h.hr.2])]

lemma uncrowded (h : Slack a) (ha : Allowed (1-a.d) X) (hx : x ∈ X) :
    12 - ((bonds a X x).card:ℝ) ≤ loss a X x := by
  rw [loss_split h]
  exact le_add_of_nonneg_right (sum_nonneg (cost_nn h ha hx))

lemma loss_nn (H : L12) (h : Slack a) (ha : Allowed (1-a.d) X) (hx : x ∈ X) :
    0 ≤ loss a X x := by
  by_cases hk : 13 ≤ (bonds a X x).card
  · exact h.sig.le.trans (crowded H h ha hx hk)
  · have k : ((bonds a X x).card:ℝ) ≤ 12 := by exact_mod_cast (show (bonds a X x).card ≤ 12 by omega)
    linarith [uncrowded h ha hx]

lemma tight (H : L12) (h : Slack a) (ha : Allowed (1-a.d) X) (hx : x ∈ X)
    (hl : loss a X x < min 1 (σ a)) :
    (bonds a X x).card = 12 ∧ ∀ y ∈ bonds a X x, coeff a * (dist x y - 1)^2 ≤ loss a X x := by
  have hk : (bonds a X x).card = 12 := by
    have hk : ¬ 13 ≤ (bonds a X x).card := fun e =>
      (lt_min_iff.mp hl).2.not_ge (crowded H h ha hx e)
    have k : (11:ℝ) < (bonds a X x).card := by linarith [uncrowded h ha hx,(lt_min_iff.mp hl).1]
    have : 11 < (bonds a X x).card := by exact_mod_cast k
    omega
  refine ⟨hk,fun y hy => ?_⟩
  obtain ⟨hy',hn,hu⟩ := (mem_bonds h ha).mp hy
  rw [loss_split h,hk]
  norm_num
  exact le_trans (U_quad h (ha hx hy' hn.symm) (by linarith [h.hr.2]))
    (single_le_sum (cost_nn h ha hx) hy)

def Twelve (X : Set E) := ∀ x ∈ X,
  ∃ F : Finset E, F.card = 12 ∧ (F : Set E) = {y ∈ X | dist x y = 1}

lemma loss_zero (H : L12) (h : Slack a) (ha : Allowed (1-a.d) X)
    (hl : ∀ x ∈ X, loss a X x = 0) : Packing X ∧ Twelve X := by
  have t (x) (hx : x ∈ X) := tight H h ha hx ((hl x hx).trans_lt (lt_min one_pos h.sig))
  have e (x) (hx : x ∈ X) (y) (hy : y ∈ X) (hn : y ≠ x) (hd : dist x y < rad a) :
      dist x y = 1 := by
    have b := (t x hx).2 y ((mem_bonds h ha).mpr ⟨hy,hn,hd⟩)
    rw [hl x hx] at b
    by_contra hne
    exact (mul_pos h.co (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).not_ge b
  constructor
  · intro x hx y hy hn
    by_contra! hd
    exact hd.ne (e x hx y hy hn.symm (hd.trans h.hr.1))
  · intro x hx
    refine ⟨_,(t x hx).1,?_⟩
    ext y
    simp only [mem_coe, mem_bonds h ha,Set.mem_setOf_eq]
    exact ⟨fun ⟨hy,hn,hd⟩ => ⟨hy,e x hx y hy hn hd⟩,
      fun ⟨hy,hd⟩ => ⟨hy, fun h' => by simp [h'] at hd,hd.trans_lt h.hr.1⟩⟩

end Ground
