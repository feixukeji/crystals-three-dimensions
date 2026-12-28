import Mie.Second

noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset Real Filter Topology
namespace Mie
open Hcp
set_option maxHeartbeats 1050000
variable {m n A Q ε : ℝ} {p : E} {F : Finset E}

/-- Directed energy and reference energy beyond the second shell. -/
def outerRow (m n : ℝ) (F : Finset E) (p : E) :=
  cellTerms m n F p - secondRow m n F p + remote m n F p

def outerRef (m n A Q : ℝ) :=
  2*e m n (shape A Q) - firstSum m n A Q - 6*W m n (A+Q)

def thirdRef (m n A Q : ℝ) :=
  2*W m n (third A Q) + 6*W m n (3*A) + 12*W m n (2*A+Q)

def remainderSet := Hcp.inner ∪ ((box.filter (inShell 27 0)) ∪ (box.filter (inShell 21 6)))

lemma remainder_iff (i : Index) : i ∈ remainderSet ↔ hor i + ver i < 33 := by
  simp only [remainderSet,Hcp.inner,mem_union,mem_filter]
  constructor
  · unfold inShell; omega
  · intro t
    have e := small_index i t
    by_cases h : hor i + ver i < 27
    · exact .inl ⟨e,h⟩
    · exact .inr ((counts.2.2.2.2.2.2 i e (le_of_not_gt h) t).imp (And.intro e) (And.intro e))

lemma remainder_sum (s : Steep m n) (h : nearBox A Q) :
    ∑ i ∈ remainderSet, term m n (shape A Q) i =
      firstSum m n A Q + 6*W m n (A+Q) + thirdRef m n A Q := by
  let U := box.filter (inShell 27 0)
  let T := box.filter (inShell 21 6)
  have hu (i) (hi : i ∈ U) : hor i = 27 ∧ ver i = 0 := (mem_filter.mp hi).2
  have ht (i) (hi : i ∈ T) : hor i = 21 ∧ ver i = 6 := (mem_filter.mp hi).2
  have d : Disjoint U T := disjoint_left.mpr fun i hi hj =>
    (show (27:ℤ) ≠ 21 by decide) ((hu i hi).1.symm.trans (ht i hj).1)
  have hd : Disjoint Hcp.inner (U ∪ T) := by
    rw [disjoint_left]
    intro i hi b
    have hx := (mem_filter.mp hi).2
    rcases mem_union.mp b with b|b
    · obtain ⟨l,u⟩ := hu i b; omega
    · obtain ⟨l,u⟩ := ht i b; omega
  have hU : U.card = 6 ∧ T.card = 12 := counts.2.2.2.2.2.1
  have a (i) (hi : i ∈ U) : term m n (shape A Q) i = W m n (3*A) := by
    rw [term_eq _ _ h,lensq,(hu i hi).1,(hu i hi).2]; push_cast; ring_nf
  have b (i) (hi : i ∈ T) : term m n (shape A Q) i = W m n (2*A+Q) := by
    rw [term_eq _ _ h,lensq,(ht i hi).1,(ht i hi).2]; push_cast; ring_nf
  rw [remainderSet,sum_union hd,shells s h,sum_union d,sum_congr rfl a,sum_congr rfl b,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hU.1,hU.2,thirdRef]
  push_cast; ring

lemma outer_limit (s : Steep m n) (h : nearBox A Q) :
    Tendsto (fun T : Finset Index => ∑ i ∈ T \ remainderSet, term m n (shape A Q) i)
      atTop (𝓝 (outerRef m n A Q - thirdRef m n A Q)) := by
  have t := Filter.Tendsto.sub_const
    (show Tendsto (fun T : Finset Index => ∑ i ∈ T, term m n (shape A Q) i)
      atTop (𝓝 (2*e m n (shape A Q))) from series s _) (∑ i ∈ remainderSet, term m n (shape A Q) i)
  rw [remainder_sum s h,show 2*e m n (shape A Q) -
    (firstSum m n A Q + 6*W m n (A+Q) + thirdRef m n A Q) =
    outerRef m n A Q - thirdRef m n A Q by unfold outerRef; ring] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop remainderSet] with T hT
  rw [← remainder_sum s h,← sum_sdiff hT,add_sub_cancel_right]

lemma outer_upper (s : Steep m n) (h : BoxMin m n A Q) :
    outerRef m n A Q ≤ 2*W m n (8/3)+18*W m n 3 + 0.001*lip n^2 := by
  have u : outerRef m n A Q - thirdRef m n A Q ≤ 0 := by
    apply le_of_tendsto (outer_limit s h.1)
    filter_upwards with T
    apply sum_nonpos
    intro i hi
    have e : i ∉ Hcp.inner := fun t => (mem_sdiff.mp hi).2 (mem_union_left _ t)
    have hr : 1 ≤ ‖point (shape A Q) i‖ := by
      nlinarith [outside_ideal i e,comparison h.1 i,actual h.1 i,norm_nonneg (point (shape A Q) i)]
    exact (attraction s hr).trans (neg_nonpos.mpr (rpow_nonneg (norm_nonneg _) _))
  have a := h.compressed s (T:=A) (.inl rfl)
  have q := h.compressed s (T:=Q) (.inr rfl)
  have e {z t : ℝ} (hz : 2.64 ≤ z) (ht : 2.64 ≤ t) (b : |t-z| ≤ lip n) :
      W m n z ≤ W m n t + 0.000001*lip n^2 := by
    linarith only [slope_drop s (by norm_num) (lipschitz_high s) hz ht,
      mul_le_mul_of_nonneg_left b (lip_nn n)]
  have ez := lip_nn n
  have g := h.1.1
  have k := h.1.2.2.1
  have b := e (z := third A Q) (t := 8/3) (by unfold third; linarith)
    (by norm_num) (by unfold third; rw [abs_le]; constructor <;> linarith)
  have c := e (z := 3*A) (t := 3) (by linarith) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith)
  have d := e (z := 2*A+Q) (t := 3) (by linarith) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith)
  unfold thirdRef at u
  linarith only [u,b,c,d,sq_nonneg (lip n)]

lemma outer_neg (s : Steep m n) (h : BoxMin m n A Q) : outerRef m n A Q ≤ 0 := by
  have e : W m n 3 ≤ 0 := by
    rw [W_eq _ _ (by norm_num)]
    exact (attraction s (by nlinarith [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ)≤3)] :
      1 ≤ √3)).trans (neg_nonpos.mpr (rpow_nonneg (sqrt_nonneg _) _))
  linarith only [outer_upper s h,e,return_upper s,lip_sq s,gain_pos n]

namespace Star.Fan
variable (f : Fan F p)

def amount (m n ε : ℝ) (d : ℕ) :=
  (if d = 24 then (W m n (8/3) - 0.001*lip n*ε)/3 else 0) +
  (if d = 27 then (W m n 3 - 0.001*lip n*ε)/2 else 0)

lemma higher_table (s : Steep m n) (hp : p ∈ F) (hd : Deep n F p 15)
    (ht : 0 ≤ ε ∧ ε ≤ 0.000001) (hl : LocalError ε F p) :
    (∑ ij : I × I, amount m n ε (D f.h ij.1 ij.2)) ≤ cellTerms m n F p - secondRow m n F p := by
  rw [cellTerms,secondRow,ite_eq_left hd,ite_eq_left hd,f.sum_radial,f.sum_radial,
    Fintype.sum_prod_type,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [f.sum_radial,f.sum_radial,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  by_cases d : D f.h i j = 18
  · have b := f.diagonal d
    have hb : 1.2 < dist (f.v i) (f.v j) ∧ dist (f.v i) (f.v j) ≤ 1.90 :=
      ⟨by linarith [b.1],by linarith [b.2]⟩
    rw [band,ite_eq_left hb,ite_eq_left b,f.common_four Ground.l12 s (hd.restrict p (by norm_num)) hp d]
    norm_num [amount,d]
  · have b := f.pair_lower Ground.l12 s hp hd ht hl i j
    rw [ite_eq_right (mt (f.diag_iff s hp (hd.restrict p (by norm_num))).mp d),sub_zero]
    simpa only [amount,allowance,ite_eq_right d,zero_add] using b

lemma higher_advantage (s : Steep m n) (hp : p ∈ F) (hd : Deep n F p 15)
    (ht : 0 ≤ ε ∧ ε ≤ 0.000001) (hl : LocalError ε F p) :
    2*W m n (8/3)+18*W m n 3 + (if f.h then 0 else 1.98*gain n) - 0.024*lip n*ε ≤
      cellTerms m n F p - secondRow m n F p := by
  apply le_trans _ (f.higher_table s hp hd ht hl)
  obtain ⟨_,_,c₃,c₄,_⟩ := shell_counts f.h
  unfold orderedShell at c₃ c₄
  simp only [amount,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,c₃,c₄]
  cases f.h <;> norm_num <;> linarith only [three_lower s,return_upper s,gain_pos n,
    mul_nonneg (lip_nn n) ht.1]

end Star.Fan
end Mie
