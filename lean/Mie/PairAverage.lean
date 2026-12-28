import Mie.ShiftCost

noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset Real
namespace Mie.Frames
open Hcp
set_option maxHeartbeats 1350000
variable {m n A Q t : ℝ} {F : Finset E} {a : Flag} {i j : Index}
variable (f : Frames n A Q F)

def averaged (t : ℝ) (i j : Index) :=
  ∑ a ∈ flags n A Q F t, (dist (f.place a i) (f.place a j)^2 -
    lensq (A+strainA A F a.2) (Q+strainQ Q F a.2) (relative i j))

def moment (t : ℝ) (i : Index) := f.averaged t origin i

lemma actual_gap (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (ht : 1 ≤ t) (hd : a ∈ flags n A Q F t) (hi : ‖point 0 i‖ ≤ 4*t)
    (hj : ‖point 0 j‖ ≤ 4*t) :
    |dist (f.place a i) (f.place a j) - ‖point (shape A Q) (relative i j)‖| ≤
      2*accuracy n A Q F a.2 t := by
  obtain ⟨hp,b⟩ := flag_mem.mp hd
  have d := dist_change.trans (add_le_add (f.match_point s h ha hp ht b a.1 (i:=i) (by linarith)).2
    (f.match_point s h ha hp ht b a.1 (i:=j) (by linarith)).2)
  rw [dist_add_left,(f.axes a.1 a.2).isometry.dist_eq,← relative_dist,← two_mul] at d
  exact d

lemma actual_sq (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (ht : 1 ≤ t) (hd : a ∈ flags n A Q F t) (hi : ‖point 0 i‖ ≤ 4*t)
    (hj : ‖point 0 j‖ ≤ 4*t) (hk : ‖point 0 (relative i j)‖ ≤ 4*t) :
    |dist (f.place a i) (f.place a j)^2 - lensq A Q (relative i j)| ≤
      1e9*t^3*√(workMass n A Q F a.2 (120*t)) := by
  have b := f.actual_gap s h ha ht hd hi hj
  have d := (flag_mem.mp hd).2.precise ht
  have e : |dist (f.place a i) (f.place a j) + ‖point (shape A Q) (relative i j)‖| ≤ 12.5*t := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [abs_le.mp b,d,ht,hk,(norm_comparison h.1 (relative i j)).2]
  rw [← actual h.1,sq_sub_sq,abs_mul]
  have u := mul_le_mul e b (abs_nonneg _) (by positivity)
  unfold accuracy at u
  linarith only [u]

lemma move_error (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (ht : 1 ≤ t) {k : Index} (hk : ‖point 0 k‖ ≤ 4*t)
    (hi : ‖point 0 i‖ ≤ 4*t) (hj : ‖point 0 j‖ ≤ 4*t)
    (hl : ‖point 0 (relative i j)‖ ≤ 4*t) :
    |∑ a ∈ flags n A Q F t \ f.moves t k, (dist (f.place a i) (f.place a j)^2 -
        lensq A Q (relative i j))| ≤ unitError n A Q F t := by
  apply small_sum ha ht sdiff_subset
  intro a h'
  obtain ⟨hd,hn⟩ := mem_sdiff.mp h'
  obtain ⟨hp,b⟩ := flag_mem.mp hd
  have d : dist a.2 (f.place a k) ≤ 10*t := by
    have u := located_length.trans (f.match_point s h ha hp ht b a.1 (i:=k) (by linarith)).2
    unfold place loc
    linarith only [hk,(norm_comparison h.1 k).2,b.precise ht,abs_le.mp u,ht]
  exact (f.actual_sq s h ha ht hd hi hj hl).trans
    (allowance_bound ht d fun e => hn (mem_filter.mpr ⟨hd,e⟩))

lemma origin_rel (i : Index) : relative origin i = i := by simp [relative,origin]

lemma pair_moment (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (ht : 1 ≤ t) (hi : ‖point 0 i‖ ≤ 4*t) (hj : ‖point 0 j‖ ≤ 4*t)
    (hk : ‖point 0 (relative i j)‖ ≤ 4*t) :
    |f.averaged t i j - f.moment t (relative i j)| ≤ 2*unitError n A Q F t := by
  let g := fun r : ℝ => r^2-lensq A Q (relative i j)
  let S := flags n A Q F t
  have e : f.averaged t i j - f.moment t (relative i j) =
      (∑ a ∈ S, g (dist (f.place a i) (f.place a j))) -
      (∑ a ∈ S, g (dist (f.place a origin) (f.place a (relative i j)))) := by
    simp only [moment,averaged,S,g,origin_rel,sum_sub_distrib]; ring
  have u := f.move_error s h ha ht hi hi hj hk
  have v := f.move_error s h ha ht (k:=inverse i) (by rw [inverse_length]; exact hi)
    (i:=origin) (by rw [point_zero,norm_zero]; linarith) hk (by rw [origin_rel]; exact hk)
  rw [origin_rel] at v
  have a : f.moves t i ⊆ S := filter_subset _ _
  have b : f.moves t (inverse i) ⊆ S := filter_subset _ _
  have z : (∑ a ∈ f.moves t (inverse i), g (dist (f.place a origin) (f.place a (relative i j)))) =
      ∑ a ∈ f.moves t i, g (dist (f.place a i) (f.place a j)) := by
    rw [f.move_sum s h ha ht hi hj hk]
    apply sum_congr rfl
    intro c hc
    rw [show f.place c origin = c.2 from f.loc_self (flag_mem.mp (b hc)).1 ha c.1]
  rw [e,← sum_sdiff a,← sum_sdiff (f:=fun a => g (dist (f.place a origin) (f.place a (relative i j)))) b,z,
    add_sub_add_right_eq_sub]
  exact (abs_sub _ _).trans ((add_le_add u v).trans_eq (by ring))

end Mie.Frames
