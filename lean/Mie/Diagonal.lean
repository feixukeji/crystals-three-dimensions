import Mie.Octa
import Mie.Cell

noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E)
open Ground.Star
namespace Mie

variable {F : Finset E} {o k i j u v : E} {n m ε : ℝ}

lemma Diag.axis (h : Diag i j) : 0.39 ≤ ‖(Axis.of i j).v‖^2 := by
  linarith only [Axis.length i j,pow_le_pow_left₀ (by norm_num) h.1 2]

def AccurateAt (ε : ℝ) (F : Finset E) (i : E) :=
  ∀ j ∈ first F i, |dist i j-1| ≤ ε

def LocalError (ε : ℝ) (F : Finset E) (o : E) :=
  ∀ y ∈ around F o 2, AccurateAt ε F y

lemma Deep.local_error (h : Deep n F o 5) : LocalError (δ n) F o :=
  fun _ hy => (h _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
    by linarith [(Finset.mem_filter.mp hy).2]⟩)).2

lemma edge_sq (s : 0 ≤ ε ∧ ε ≤ 0.000001) (h : AccurateAt ε F i) (hm : j ∈ F) (e : Edge i j) :
    |dist i j ^2 - 1| ≤ 2.001 * ε := by
  have t := h j ((edge_first hm).mpr e)
  have l : |dist i j + 1| ≤ 2.001 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [(abs_le.mp t).2,(s).2]
  rw [show dist i j ^2-1 = (dist i j+1)*(dist i j-1) by ring, abs_mul]
  exact mul_le_mul l t (abs_nonneg _) (by norm_num)

lemma Square.accurate (h : Square i j u v) (s : 0 ≤ ε ∧ ε ≤ 0.000001) (hi : AccurateAt ε F i)
    (hj : AccurateAt ε F j) (hu : u ∈ F) (hv : v ∈ F) :
    Axis.Accurate (Axis.of i j) (Axis.of u v) (2.001 * ε) := by
  simp only [Axis.Accurate,Axis.plus_of,Axis.minus_of]
  exact ⟨edge_sq s hi hu h.iu,edge_sq s hi hv h.iv,edge_sq s hj hu h.ju,edge_sq s hj hv h.jv⟩

lemma Octa.bounds (h : Octa o k i j u v) (s : 0 ≤ ε ∧ ε ≤ 0.000001)
    (ho : AccurateAt ε F o) (hk : AccurateAt ε F k) (hi : AccurateAt ε F i) (hj : AccurateAt ε F j)
    (mi : i ∈ F) (mj : j ∈ F) (mu : u ∈ F) (mv : v ∈ F) :
    |dist o k^2-2| ≤ 12.2*ε ∧ |dist i j^2-2| ≤ 12.2*ε ∧
    |dist u v^2-2| ≤ 12.2*ε ∧ ‖o+k-(i+j)‖ ≤ 8.01*ε ∧
      ‖i+j-(u+v)‖ ≤ 8.01*ε ∧ ‖u+v-(o+k)‖ ≤ 8.01*ε := by
  have ab := h.left.accurate s ho hk mi mj
  have ac := h.right.accurate s ho hk mu mv
  have bc := h.base.accurate s hi hj mu mv
  obtain ⟨hd,hu⟩ := s
  have ha : Axes (Axis.of o k).v (Axis.of i j).v (Axis.of u v).v :=
    ⟨h.left.ij.axis,h.base.ij.axis,h.base.uv.axis,by linarith [ab.cross],
      by linarith [ac.cross],by linarith [bc.cross]⟩
  have cost : 6*(2.001*ε+4*(2.001*ε)^2) ≤ 12.2*ε := by nlinarith
  have mid {x y z w : E} (b :
      ‖(Axis.of x y).c-(Axis.of z w).c‖^2 ≤ 4*(2.001*ε)^2) :
      ‖x+y-(z+w)‖ ≤ 8.01*ε := by
    simp only [Axis.of,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at b
    nlinarith [norm_nonneg (x+y-(z+w))]
  rw [Axis.length,Axis.length,Axis.length]
  exact ⟨(Axis.recover ha ab bc ac.symm).trans cost,
    (Axis.recover ha.cycle bc ac.symm ab).trans cost,
    (Axis.recover ha.cycle.cycle ac.symm ab bc).trans cost,
    mid (Axis.midpoints ha ab bc ac.symm),mid (Axis.midpoints ha.cycle bc ac.symm ab),
    mid (Axis.midpoints ha.cycle.cycle ac.symm ab bc)⟩

/-- The same completed octahedron gives both the diagonal lengths
and quantitative midpoint agreement. -/
theorem Deep.diagonal_error {a b : I} (hd : Deep n F o 5) (H : Ground.L12) (s : Steep m n)
    (ht : 0 ≤ ε ∧ ε ≤ 0.000001) (hl : LocalError ε F o)
    (ho : o ∈ F) (f : Star.Fan F o) (hab : D f.h a b = 18) :
    ∃ i ∈ first F o, ∃ j ∈ first F o, ∃ k ∈ F, Octa o k i j (f.v a) (f.v b) ∧
      |dist (f.v a) (f.v b)^2-2| ≤ 12.2*ε ∧
      ‖i+j-(f.v a+f.v b)‖ ≤ 8.01*ε ∧ ‖f.v a+f.v b-(o+k)‖ ≤ 8.01*ε := by
  obtain ⟨i,j,hi,hj,sq⟩ := f.base_square _ _ hab
  obtain ⟨k,hk,oc⟩ := hd.complete H s ho hi hj (f.member a) (f.member b) sq
  have g {p : E} (h : p ∈ first F o) : AccurateAt ε F p :=
    hl p (Finset.mem_filter.mpr ⟨(first_mem.mp h).1.2,by linarith [(first_mem.mp h).2]⟩)
  have gk : AccurateAt ε F k := hl k (Finset.mem_filter.mpr ⟨hk,by linarith [oc.left.ij.2]⟩)
  obtain ⟨_,_,l,_,b,c⟩ := oc.bounds ht (hl o (Finset.mem_filter.mpr ⟨ho,by norm_num⟩)) gk (g hi) (g hj)
    (first_mem.mp hi).1.2 (first_mem.mp hj).1.2 (f.radial a).1 (f.radial b).1
  exact ⟨i,hi,j,hj,k,hk,oc,l,b,c⟩

theorem Deep.diagonal {a b : I} (hd : Deep n F o 5) (H : Ground.L12) (s : Steep m n)
    (ho : o ∈ F) (f : Star.Fan F o) (hab : D f.h a b = 18) :
    ∃ i ∈ first F o, ∃ j ∈ first F o, ∃ k ∈ F, Octa o k i j (f.v a) (f.v b) ∧
      |dist (f.v a) (f.v b)^2-2| ≤ 12.2*δ n ∧
      ‖i+j-(f.v a+f.v b)‖ ≤ 8.01*δ n ∧ ‖f.v a+f.v b-(o+k)‖ ≤ 8.01*δ n :=
  hd.diagonal_error H s ⟨(delta_bounds s).1.le,(delta_bounds s).2⟩ hd.local_error ho f hab
end Mie
