import Mie.Window

noncomputable section
open scoped Classical
open Ground (E Rotation)
open Ground.Star Finset Real
namespace Mie
open Mie.Star Hcp
set_option maxHeartbeats 1450000
set_option maxRecDepth 8192

namespace Hcp
def relative (i j : Index) : Index :=
  if i.1 then (!j.1,i.2-j.2) else (j.1,j.2-i.2)
def inverse (i : Index) := relative i origin
def signed (i : Index) (v : E) := if i.1 then -v else v
def orient (i : Index) (U : Rotation) :=
  if i.1 then U.trans (LinearIsometryEquiv.neg ℝ) else U

lemma orient_apply (i : Index) (U : Rotation) (v : E) : orient i U v = U (signed i v) := by
  unfold orient signed; split <;> simp

lemma orient_dist (i : Index) (U V : Rotation) (v : E) :
    dist (orient i U v) (V v) = dist (orient (inverse i) V v) (U v) := by
  simp only [orient_apply,inverse,relative,signed,origin]
  cases h : i.1 <;> simp [dist_eq_norm_sub,norm_sub_rev,neg_sub_left,add_comm]

lemma relative_pos (x : Shape) (i j : Index) :
    signed i (point x (relative i j)) = point x j-point x i := by
  obtain ⟨e,i,j₀,k⟩ := i
  obtain ⟨f,l,r,t⟩ := j
  cases e <;> cases f <;> simp [signed,point,relative,node,sub_smul] <;> abel

lemma relative_dist (x : Shape) (i j : Index) :
    ‖point x (relative i j)‖ = dist (point x i) (point x j) := by
  have t := congrArg norm (relative_pos x i j)
  rw [← dist_eq_norm_sub,dist_comm] at t
  unfold signed at t; split at t <;> simpa using t

lemma inverse_length (x : Shape) (i : Index) :
    ‖point x (inverse i)‖ = ‖point x i‖ := by rw [inverse,relative_dist,point_zero,dist_zero_right]

lemma inverse_twice (i : Index) : inverse (inverse i) = i := by
  obtain ⟨e,i⟩ := i
  cases e <;> simp [inverse,relative,origin]

lemma signed_mem (x : Shape) (i : Index) {v : E} (hv : v ∈ P x) :
    point x i + signed i v ∈ P x := by
  obtain ⟨j,rfl⟩ := (point_range _).symm.subset hv
  obtain ⟨e,i⟩ := i
  obtain ⟨f,j⟩ := j
  let k : Index := if e then (!f,i-j) else (f,i+j)
  have h : relative (e,i) k = (f,j) := by cases e <;> simp [relative,k]
  rw [← h,relative_pos,add_sub_cancel]
  exact point_mem _ _
end Hcp

def labeling (n A Q : ℝ) (F : Finset E) (p : E) (U : I → Rotation) :=
  ∃ f : Hex F p, ∀ l i,
    dist (f.v (ren l i)) (p+U l (step (shape A Q) i)) ≤ 12000*√(workMass n A Q F p 2)

structure Frames (n A Q : ℝ) (F : Finset E) where
  axes : I → E → Rotation
  valid : ∀ p ∈ F, Clear n F p 80 → labeling n A Q F p (fun l => axes l p)

variable {m n A Q t : ℝ} {F : Finset E} {p q : E} {U : Rotation}
theorem frames_exist (s : Steep m n) (h : BoxMin m n A Q) (F : Finset E) :
    Nonempty (Frames n A Q F) := by
  have e (p) : ∃ U, p ∈ F → Clear n F p 80 → labeling n A Q F p U := by
    by_cases b : p ∈ F ∧ Clear n F p 80
    · obtain ⟨g,hg⟩ := b.2.fan (by norm_num) Ground.l12 s b.1
      let f : Hex F p := ⟨g,hg⟩
      let r := fun l => (⟨g.relabel hg l,rfl⟩ : Hex F p)
      choose U hU using fun l => mass_frame s h b.1 (b.2.restrict p (by norm_num)) (r l)
      exact ⟨U,fun _ _ => ⟨f,hU⟩⟩
    exact ⟨fun _ => LinearIsometryEquiv.refl ℝ E,fun hp hd => False.elim (b ⟨hp,hd⟩)⟩
  choose U hU using e
  exact ⟨⟨fun l p => U p l,hU⟩⟩

namespace Frames
variable (f : Frames n A Q F)

lemma fit (hp : p ∈ F) (hd : Clear n F p 80) (l : I) :
    ∃ g : Hex F p, g.Aligned (shape A Q) (f.axes l p) (12000*√(workMass n A Q F p 2)) := by
  obtain ⟨g,hg⟩ := f.valid p hp hd
  exact ⟨⟨g.relabel g.hex l,rfl⟩,hg l⟩

lemma framed (l : I) (p) (hp : p ∈ F) (hd : Clear n F p 80) :
    Framed n A Q F p (f.axes l p) := by
  obtain ⟨g,hg⟩ := f.fit hp hd l
  have b := mass_mono (n:=n) (A:=A) (Q:=Q) (F:=F)
    (show dist p p+2 ≤ 40*1 by norm_num)
  have l := b.trans (spread_ball (work_nn n A Q F) (t:=1) le_rfl p)
  rw [one_pow,mul_one] at l
  exact ⟨g,fun i => (hg i).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt l) (by norm_num))⟩

abbrev loc (l : I) (p : E) (i : Index) := locate F p (shape A Q) (f.axes l p) i

lemma match_point (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (hp : p ∈ F) (ht : 1 ≤ t) (hd : Ready n A Q F p t) (l : I) {i : Index}
    (hi : ‖point 0 i‖ ≤ 5*t) :
    f.loc l p i ∈ F ∧ dist (f.loc l p i) (p+f.axes l p (point (shape A Q) i)) ≤ accuracy n A Q F p t := by
  obtain ⟨g,hg⟩ := f.fit hp (hd.clear ht) l
  obtain ⟨q,hq,b⟩ := (hd.chart s h ha hp ht g hg).1 _ (point_mem _ i)
    (by linarith [(norm_comparison h.1 i).2])
  have e : dist q (p+f.axes l p (point (shape A Q) i)) ≤ 0.0001 := by linarith [hd.precise ht]
  unfold loc; rw [locate_eq ha hq e]
  exact ⟨hq,b⟩

lemma loc_self (hp : p ∈ F) (ha : Apart 0.99 F) (l : I) : f.loc l p origin = p :=
  locate_eq ha hp (by simp; norm_num)

lemma distinct_axes (h : nearBox A Q) (ha : Apart 0.99 F) (hp : p ∈ F)
    (ht : 1 ≤ t) (hd : Ready n A Q F p t) {l r : I}
    (b : ∀ v : E, dist (f.axes l p v) (f.axes r p v) ≤ 0.1*‖v‖) : l = r := by
  obtain ⟨g,hg⟩ := f.valid p hp (hd.clear ht)
  have e (i : I) : ren l i = ren r i := by
    apply g.inj
    by_contra ne
    have z := ha (g.radial _).1 (g.radial _).1 ne
    have u := b (step (shape A Q) i)
    rw [← dist_add_left p] at u
    have n₀ : ‖step (shape A Q) i‖ ≤ 1.01 := by
      have v := (norm_sub_norm_le _ _).trans
        (show ‖step (shape A Q) i-step 0 i‖ ≤ 0.001 from step_near (small_box h) i)
      linarith [step_unit i]
    have w := (hd.star ht).trans (hd.precise ht)
    have d := dist_triangle (g.v (ren l i)) (p+f.axes l p (step (shape A Q) i)) (g.v (ren r i))
    have a := dist_triangle_right (p+f.axes l p (step (shape A Q) i)) (g.v (ren r i))
      (p+f.axes r p (step (shape A Q) i))
    linarith only [d,a,z,w,u,n₀,hg l i,hg r i]
  exact (show ∀ l r, ren l 0 = ren r 0 → ren l 1 = ren r 1 → ren l 6 = ren r 6 → l = r
    by decide +kernel) _ _ (e 0) (e 1) (e 6)
end Frames
end Mie
