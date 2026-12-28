import Mie.Horizontal

/-! Squared first-bond errors at two independent reference lengths.
Each end of a diagonal sees one bond of each kind across the other
diagonal. The common reference in the two sums is therefore A+Q. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Ground (E)
open Ground.Star Finset
namespace Mie
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

def targetSq (F : Finset E) (A Q : ℝ) (p q : E) :=
  if Horizontal F p q then A else Q

def SquaredFit (F : Finset E) (p : E) (A Q σ : ℝ) :=
  ∀ y ∈ around F p 2, ∀ z ∈ first F y, |dist y z ^ 2 - targetSq F A Q y z| ≤ σ

variable {F : Finset E} {m n A Q σ Z : ℝ} {o p i j u v k : E}

lemma target_sum (H : Ground.L12) (s : Steep m n) (h : Clear n F p 15)
    (hp : p ∈ F) (hu : u ∈ F) (hv : v ∈ F) (pu : Edge p u) (pv : Edge p v)
    (uv : Diag u v) (A Q : ℝ) : targetSq F A Q p u + targetSq F A Q p v = A+Q := by
  obtain ⟨f,hf⟩ := h.fan le_rfl H s hp
  obtain ⟨a,rfl⟩ := f.index hu pu
  obtain ⟨b,rfl⟩ := f.index hv pv
  have l := (Star.distinct f.h a b (fun e => uv.ne (by rw [e]))).resolve_left
    (fun e => by linarith [uv.1,(f.bond.mpr e).2])
  have ub : D f.h a b < 24 := by
    by_contra! h'
    linarith [uv.2,f.dist_of_code H s (h.1.restrict p (by norm_num)) hp h']
  have sq : D true a b = 18 := by
    have := (Star.dist_codes f.h a b).2
    rw [← hf]; omega
  have alt : ∀ a b, D true a b = 18 → (a < 6 ↔ ¬ b < 6) := by decide +kernel
  simp only [targetSq,f.horizontal,hf,true_and,alt a b sq]
  by_cases hb : b < 6 <;> simp [hb,add_comm]

namespace Axis

def Across (p u v : E) (Z σ : ℝ) :=
  |dist p u^2 + dist p v^2 - Z| ≤ 2*σ

def Balanced (a b : Axis) (Z σ : ℝ) :=
  Across a.plus b.plus b.minus Z σ ∧ Across a.minus b.plus b.minus Z σ ∧
  Across b.plus a.plus a.minus Z σ ∧ Across b.minus a.plus a.minus Z σ

variable {a b c : Axis}

lemma Balanced.symm (h : Balanced a b Z σ) : Balanced b a Z σ :=
  ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

lemma Balanced.proj (h : Balanced a b Z σ) : |⟪a.v,a.c-b.c⟫| ≤ σ/2 := by
  have id : dist a.plus b.plus ^ 2 + dist a.plus b.minus ^ 2 -
      dist a.minus b.plus ^ 2 - dist a.minus b.minus ^ 2 = 8*⟪a.v,a.c-b.c⟫ := by
    simp only [plus,minus,dist_eq_norm_sub,← real_inner_self_eq_norm_sq,inner_add_left,
      inner_add_right,inner_sub_left,inner_sub_right,real_inner_comm a.v a.c,real_inner_comm a.v b.c]
    ring
  rw [abs_le]
  constructor <;> linarith only [id,abs_le.mp h.1,abs_le.mp h.2.1]

lemma centers (ha : Axes a.v b.v c.v) (ab : Balanced a b Z σ)
    (bc : Balanced b c Z σ) (ca : Balanced c a Z σ) :
    ‖a.c-b.c‖^2 ≤ 4*σ^2 := by
  apply ha.center_bound ab.proj
  · rw [← neg_sub b.c a.c,inner_neg_right,abs_neg]
    exact ab.symm.proj
  · rw [show a.c-b.c = (c.c-b.c) - (c.c-a.c) by abel,inner_sub_right]
    exact (abs_sub _ _).trans ((add_le_add bc.symm.proj ca.proj).trans_eq (by ring))

lemma balanced_sum (ha : Axes a.v b.v c.v) (ab : Balanced a b Z σ)
    (bc : Balanced b c Z σ) (ca : Balanced c a Z σ) :
    |‖a.v‖^2+‖b.v‖^2-Z/2| ≤ σ+4*σ^2 := by
  have t := centers ha ab bc ca
  have he := double_sum a b
  unfold four at he
  rw [abs_le]
  constructor <;> linarith only [he,t,abs_le.mp ab.1,abs_le.mp ab.2.1,
    sq_nonneg ‖a.c-b.c‖,sq_nonneg σ]

lemma balanced_recover (ha : Axes a.v b.v c.v) (ab : Balanced a b Z σ)
    (bc : Balanced b c Z σ) (ca : Balanced c a Z σ) (hs : σ ≤ 0.00001) :
    |dist a.plus a.minus^2 - Z| ≤ 7*σ := by
  have e : dist a.plus a.minus ^ 2 = 4*‖a.v‖^2 := by
    rw [dist_eq_norm_sub,show a.plus-a.minus = (2:ℝ) • a.v by unfold plus minus; module,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  have hn : 0 ≤ σ := by linarith only [(abs_nonneg _).trans ab.1]
  have ht : 6*(σ+4*σ^2) ≤ 7*σ := by nlinarith
  rw [e,abs_le]
  constructor <;> linarith only [ht,abs_le.mp (balanced_sum ha ab bc ca),
    abs_le.mp (balanced_sum ha.cycle bc ca ab),abs_le.mp (balanced_sum ha.cycle.cycle ca ab bc)]

/-- Transfer the tangent of all three diagonals to the twelve first
edges. The remainder depends only on squared strain at the chosen shape. -/
theorem transfer (ha : Axes a.v b.v c.v) (ab : Balanced a b Z σ)
    (bc : Balanced b c Z σ) (ca : Balanced c a Z σ) (hs : σ ≤ 0.00001)
    {g K : ℝ} (hg : 0 ≤ g) (hK : 0 ≤ K) (U : ℝ → ℝ)
    (lower : ∀ r : ℝ, |r-Z| ≤ 7*σ → U Z + g*(r-Z) - K*(r-Z)^2 ≤ U r) :
    3*U Z + g/2*(four a b + four b c + four c a - 6*Z) - (24*g+147*K)*σ^2 ≤
      U (dist a.plus a.minus^2) + U (dist b.plus b.minus^2) + U (dist c.plus c.minus^2) := by
  have term (r : ℝ) (h : |r-Z| ≤ 7*σ) : U Z + g*(r-Z) - 49*K*σ^2 ≤ U r := by
    have he := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at he
    linarith only [lower r h,mul_le_mul_of_nonneg_left he hK]
  have he := congrArg (fun r : ℝ => g*r) (octa_identity a b c)
  linarith only [he,term _ (balanced_recover ha ab bc ca hs),
    term _ (balanced_recover ha.cycle bc ca ab hs),
    term _ (balanced_recover ha.cycle.cycle ca ab bc hs),
    mul_le_mul_of_nonneg_left (centers ha ab bc ca) hg,
    mul_le_mul_of_nonneg_left (centers ha.cycle bc ca ab) hg,
    mul_le_mul_of_nonneg_left (centers ha.cycle.cycle ca ab bc) hg]
end Axis

lemma SquaredFit.across (h : SquaredFit F o A Q σ) (H : Ground.L12) (s : Steep m n)
    (hd : Clear n F o 17) (hp : p ∈ around F o 2) (hu : u ∈ F) (hv : v ∈ F)
    (pu : Edge p u) (pv : Edge p v) (uv : Diag u v) : Axis.Across p u v (A+Q) σ := by
  have hc : Clear n F p 15 := hd.restrict p (by linarith [(mem_filter.mp hp).2])
  have he := target_sum H s hc (mem_filter.mp hp).1 hu hv pu pv uv A Q
  have a := h p hp u ((edge_first hu).mpr pu)
  have b := h p hp v ((edge_first hv).mpr pv)
  rw [Axis.Across,abs_le]
  constructor <;> linarith only [he,abs_le.mp a,abs_le.mp b]

lemma Square.balanced (sq : Square i j u v) (H : Ground.L12) (s : Steep m n)
    (hd : Clear n F o 17) (h : SquaredFit F o A Q σ)
    (hi : i ∈ around F o 2) (hj : j ∈ around F o 2)
    (hu : u ∈ around F o 2) (hv : v ∈ around F o 2) :
    Axis.Balanced (Axis.of i j) (Axis.of u v) (A+Q) σ := by
  simp only [Axis.Balanced,Axis.plus_of,Axis.minus_of]
  have sub : around F o 2 ⊆ F := filter_subset _ _
  exact ⟨h.across H s hd hi (sub hu) (sub hv) sq.iu sq.iv sq.uv,
    h.across H s hd hj (sub hu) (sub hv) sq.ju sq.jv sq.uv,
    h.across H s hd hu (sub hi) (sub hj) sq.iu.symm sq.ju.symm sq.ij,
    h.across H s hd hv (sub hi) (sub hj) sq.iv.symm sq.jv.symm sq.ij⟩

theorem Octa.relaxed (oc : Octa o k i j u v) (H : Ground.L12) (s : Steep m n)
    (hd : Clear n F o 17) (h : SquaredFit F o A Q σ) (ho : o ∈ F) (hk : k ∈ F)
    (hi : i ∈ F) (hj : j ∈ F) (hu : u ∈ F) (hv : v ∈ F) :
    Axes (Axis.of o k).v (Axis.of i j).v (Axis.of u v).v ∧
    Axis.Balanced (Axis.of o k) (Axis.of i j) (A+Q) σ ∧
    Axis.Balanced (Axis.of i j) (Axis.of u v) (A+Q) σ ∧
    Axis.Balanced (Axis.of u v) (Axis.of o k) (A+Q) σ := by
  have mo : o ∈ around F o 2 := mem_filter.mpr ⟨ho,by norm_num⟩
  have mk : k ∈ around F o 2 := mem_filter.mpr ⟨hk,by linarith [oc.left.ij.2]⟩
  have mi : i ∈ around F o 2 := mem_filter.mpr ⟨hi,by linarith [oc.left.iu.2]⟩
  have mj : j ∈ around F o 2 := mem_filter.mpr ⟨hj,by linarith [oc.left.iv.2]⟩
  have mu : u ∈ around F o 2 := mem_filter.mpr ⟨hu,by linarith [oc.right.iu.2]⟩
  have mv : v ∈ around F o 2 := mem_filter.mpr ⟨hv,by linarith [oc.right.iv.2]⟩
  refine ⟨?_,oc.left.balanced H s hd h mo mk mi mj,oc.base.balanced H s hd h mi mj mu mv,
    (oc.right.balanced H s hd h mo mk mu mv).symm⟩
  have ht : 0 ≤ δ n ∧ δ n ≤ 0.000001 := ⟨(delta_bounds s).1.le,(delta_bounds s).2⟩
  have hl := (hd.1.restrict o (r := 5) (by norm_num)).local_error
  have ab := oc.left.accurate ht (hl o mo) (hl k mk) hi hj
  have ac := oc.right.accurate ht (hl o mo) (hl k mk) hu hv
  have bc := oc.base.accurate ht (hl i mi) (hl j mj) hu hv
  exact ⟨oc.left.ij.axis,oc.base.ij.axis,oc.base.uv.axis,by linarith [ab.cross],
    by linarith [ac.cross],by linarith [bc.cross]⟩

end Mie
