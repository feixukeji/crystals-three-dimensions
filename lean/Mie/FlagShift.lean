import Mie.Recenter

noncomputable section
open scoped Classical
open Ground (E Rotation)
open Ground.Star Finset Real
namespace Mie
open Mie.Star Hcp
set_option maxHeartbeats 1100000
variable {m n A Q t : ℝ} {F : Finset E} {p q : E} {l r : I} {i j : Index}

def flags (n A Q : ℝ) (F : Finset E) (t : ℝ) :=
  (univ : Finset I) ×ˢ (F.filter fun p => Ready n A Q F p t)
abbrev Flag := I × E

lemma flag_mem {a : Flag} : a ∈ flags n A Q F t ↔ a.2 ∈ F ∧ Ready n A Q F a.2 t := by
  simp [flags]

namespace Frames
variable {f : Frames n A Q F}

lemma Compatible.symm (b : f.Compatible t i p q l r) :
    f.Compatible t (inverse i) q p r l := by
  intro v; rw [← orient_dist]; exact b v

lemma Compatible.unique (b : f.Compatible t i p q l r) {r' : I}
    (b' : f.Compatible t i p q l r') (h : nearBox A Q) (ha : Apart 0.99 F)
    (hq : q ∈ F) (ht : 1 ≤ t) (hd : Ready n A Q F q t) : r = r' := by
  apply f.distinct_axes h ha hq ht hd
  intro v
  apply (dist_triangle_left _ _ (orient i (f.axes l p) v)).trans
  linarith only [b v,b' v,norm_nonneg v,
    le_mul_of_one_le_right (dist_nonneg (x:=orient i (f.axes l p) v) (y:=f.axes r q v)) ht,
    le_mul_of_one_le_right (dist_nonneg (x:=orient i (f.axes l p) v) (y:=f.axes r' q v)) ht]

lemma Compatible.rebase (b : f.Compatible t i p q l r) (s : Steep m n)
    (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t) (hp : p ∈ F) (hq : q ∈ F)
    (dp : Ready n A Q F p t) (dq : Ready n A Q F q t) (e : f.loc l p i = q)
    (hi : ‖point 0 i‖ ≤ 4*t) (hj : ‖point 0 j‖ ≤ 4*t)
    (hk : ‖point 0 (relative i j)‖ ≤ 4*t) :
    f.loc l p j = f.loc r q (relative i j) := by
  let x := shape A Q
  have d := (f.match_point s h ha hp ht dp l (i:=i) (by linarith)).2
  rw [e] at d
  obtain ⟨mu,du⟩ := f.match_point s h ha hp ht dp l (i:=j) (by linarith)
  obtain ⟨mv,dv⟩ := f.match_point s h ha hq ht dq r (i:=relative i j) (by linarith)
  have z : dist (orient i (f.axes l p) (point x (relative i j)))
      (f.axes r q (point x (relative i j))) ≤ 0.01 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < t)
    apply (b _).trans
    unfold x; linarith only [(norm_comparison h.1 (relative i j)).2,hk,ht]
  have d₀ : dist (p+f.axes l p (point x i)) q ≤ accuracy n A Q F p t := by rw [dist_comm]; exact d
  have u := dist_add_add_le _ _ _ _ |>.trans (add_le_add d₀ z)
  rw [orient_apply,relative_pos,map_sub,show p + f.axes l p (point x i) +
      (f.axes l p (point x j) - f.axes l p (point x i)) = p+f.axes l p (point x j) by abel] at u
  by_contra ne
  have c := dist_change.trans (add_le_add du dv)
  unfold x at u
  linarith only [ha mu mv ne,abs_le.mp c,dp.precise ht,dq.precise ht,u]

lemma Compatible.back (b : f.Compatible t i p q l r) (s : Steep m n)
    (h : BoxMin m n A Q) (ha : Apart 0.99 F) (ht : 1 ≤ t) (hp : p ∈ F) (hq : q ∈ F)
    (dp : Ready n A Q F p t) (dq : Ready n A Q F q t) (e : f.loc l p i = q)
    (hi : ‖point 0 i‖ ≤ 4*t) : f.loc r q (inverse i) = p := by
  have b₀ : ‖point 0 origin‖ ≤ 4*t := by rw [point_zero,norm_zero]; linarith
  have u := b.rebase s h ha ht hp hq dp dq e hi b₀
    (by rw [relative_dist,point_zero,dist_zero_right]; exact hi)
  rw [f.loc_self hp ha] at u
  exact u.symm

variable (f)

abbrev place (a : Flag) (i : Index) := f.loc a.1 a.2 i

def moves (t : ℝ) (i : Index) :=
  (flags n A Q F t).filter fun a => Ready n A Q F (f.place a i) t

theorem move_sum (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (ht : 1 ≤ t) (hi : ‖point 0 i‖ ≤ 4*t) (hj : ‖point 0 j‖ ≤ 4*t)
    (hk : ‖point 0 (relative i j)‖ ≤ 4*t) (g : ℝ → ℝ) :
    ∑ a ∈ f.moves t i, g (dist (f.place a i) (f.place a j)) =
      ∑ a ∈ f.moves t (inverse i), g (dist a.2 (f.place a (relative i j))) := by
  have surj (u : Index) (hu : ‖point 0 u‖ ≤ 4*t) (a) (ha' : a ∈ f.moves t u) :
      ∃ b ∈ f.moves t (inverse u), b.2 = f.place a u ∧ a.2 = f.place b (inverse u) ∧
        f.Compatible t u a.2 b.2 a.1 b.1 := by
    obtain ⟨a',d⟩ := mem_filter.mp ha'
    obtain ⟨hp,dp⟩ := flag_mem.mp a'
    have hm := (f.match_point s h ha hp ht dp a.1 (i:=u) (by linarith)).1
    obtain ⟨r,b⟩ := f.align_at s h ha hp ht dp hu rfl d
    have e := b.back s h ha ht hp hm dp d rfl hu
    have w : Ready n A Q F (f.loc r (f.place a u) (inverse u)) t := by rw [e]; exact dp
    exact ⟨(r,f.place a u),mem_filter.mpr ⟨flag_mem.mpr ⟨hm,d⟩,w⟩,rfl,e.symm,b⟩
  choose map₁ h₁ e₁ v₁ b₁ using surj i hi
  have rev := surj (inverse i) (by rw [inverse_length]; exact hi)
  rw [inverse_twice] at rev
  choose map₂ h₂ e₂ v₂ b₂ using rev
  refine sum_bij' map₁ map₂ h₁ h₂ ?_ ?_ ?_
  · intro a ha'
    have e := (e₂ _ (h₁ a ha')).trans (v₁ a ha').symm
    have b := b₂ _ (h₁ a ha')
    rw [e] at b
    obtain ⟨hp,dp⟩ := flag_mem.mp (mem_filter.mp ha').1
    exact Prod.ext (b.unique (b₁ a ha').symm h.1 ha hp ht dp) e
  · intro a ha'
    have e := (e₁ _ (h₂ a ha')).trans (v₂ a ha').symm
    have b := b₁ _ (h₂ a ha')
    have c := (b₂ a ha').symm
    rw [inverse_twice] at c
    rw [e] at b
    obtain ⟨hp,dp⟩ := flag_mem.mp (mem_filter.mp ha').1
    exact Prod.ext (b.unique c h.1 ha hp ht dp) e
  · intro a ha'
    obtain ⟨hp,dp⟩ := flag_mem.mp (mem_filter.mp ha').1
    obtain ⟨hq,dq⟩ := flag_mem.mp (mem_filter.mp (h₁ a ha')).1
    have e := (b₁ a ha').rebase s h ha ht hp hq dp dq (e₁ a ha').symm hi hj hk
    exact congrArg g (congrArg₂ dist (e₁ a ha').symm e)
end Frames
end Mie
