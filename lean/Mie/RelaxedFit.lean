import Mie.Refit
import Mie.Mismatch

/-! Local rigidity with respect to the two relaxed squared bond lengths.
The alignment error vanishes exactly at the relaxed reference. -/
noncomputable section
open scoped Classical
open Ground (E Rotation)
open Ground.Star Finset Filter Topology
namespace Mie.Star.Hex
set_option maxHeartbeats 1100000
variable {x : Shape} {m n σ ε : ℝ} {F : Finset E} {p : E} (f : Hex F p)

lemma start (H : Ground.L12) (s : Steep m n) (hp : p ∈ F) (hd : Clear n F p 17)
    (hx : NearShape x) : ∃ Q, f.Aligned x Q 0.000223 := by
  have hd' := hd.1.restrict p (r := 5) (by norm_num)
  obtain ⟨Q,hQ⟩ := f.ideal H s hp hd' ⟨(delta_bounds s).1.le,(delta_bounds s).2⟩ hd'.local_error
  refine ⟨Q,fun i => (dist_triangle _ (p+Q (step 0 i)) _).trans ?_⟩
  rw [dist_add_left,Q.isometry.dist_eq,dist_comm (step 0 i)]
  linarith only [hQ i,hx i,(delta_bounds s).2]

lemma best (x : Shape) (a : ℝ) (h : ∃ Q, f.Aligned x Q a) :
    ∃ ε, 0 ≤ ε ∧ ε ≤ a ∧ (∃ Q, f.Aligned x Q ε) ∧
      ∀ Q t, f.Aligned x Q t → ε ≤ t := by
  let B := {r | ∃ Q, f.Aligned x Q r}
  have lo : ∀ r ∈ B, 0 ≤ r := fun _ ⟨_,hq⟩ => dist_nonneg.trans (hq 0)
  have b : BddBelow B := ⟨0,lo⟩
  have ne : B.Nonempty := ⟨a,h⟩
  refine ⟨sInf B,le_csInf ne lo,csInf_le b h,?_,fun Q t ht => csInf_le b ⟨Q,ht⟩⟩
  obtain ⟨u,_,hu,hl⟩ := exists_seq_strictAnti_tendsto (sInf B)
  have approx (j : ℕ) : ∃ Q, f.Aligned x Q (u j) := by
    obtain ⟨r,⟨Q,hQ⟩,ht⟩ := exists_lt_of_csInf_lt ne (hu j)
    exact ⟨Q,fun i => (hQ i).trans ht.le⟩
  choose Q hQ using approx
  obtain ⟨T,φ,hφ,lim⟩ := rotation_subseq Q
  refine ⟨T,fun i => ?_⟩
  have ht := (lim (step x i)).const_add p
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist ht)
    (hl.comp hφ.tendsto_atTop) (Eventually.of_forall fun j => hQ (φ j) i)

lemma improve (H : Ground.L12) (s : Steep m n) (hp : p ∈ F) (hd : Clear n F p 17)
    (hx : NearShape x) (hs : 0 ≤ σ ∧ σ ≤ 0.00001)
    (fit : SquaredFit F p (a x^2) (inclineSq x) σ) (Q : Rotation)
    (he : 0 ≤ ε ∧ ε ≤ 0.000223) (hQ : f.Aligned x Q ε) :
    ∃ T, f.Aligned x T (4700*σ+0.6*ε) := by
  obtain ⟨hr,hdist⟩ := f.lengths H s hp hd hs fit
  let L := 7*σ+0.00088*ε
  have hn : 0 ≤ L := by unfold L; linarith only [he.1,hs.1]
  by_cases hh : 3*L ≤ 0.000001
  · let w (i) := f.v i-p-Q (step x i)+Q (step 0 i)
    have small (i) : dist (w i) (Q (step 0 i)) ≤ ε := by
      rw [dist_eq_norm_sub,show w i-Q (step 0 i) = f.v i-(p+Q (step x i)) by unfold w; abel,
        ← dist_eq_norm_sub]
      exact hQ i
    have radial (i) : |‖w i‖^2-1| ≤ L := by
      have hu : dist (f.v i-p) (Q (step x i)) ≤ ε := by
        rw [dist_eq_norm_sub,← sub_add_eq_sub_sub,← dist_eq_norm_sub]; exact hQ i
      have hv : |‖f.v i-p‖^2-‖Q (step x i)‖^2| ≤ σ := by
        rw [Q.norm_map,← dist_eq_norm_sub,dist_comm]; exact hr i
      have t := correction hv hu
        (show dist (Q (step x i)) (Q (step 0 i)) ≤ 0.00011 by rw [Q.isometry.dist_eq]; exact hx i)
      rw [Q.norm_map,step_unit,one_pow] at t
      exact t.trans (by unfold L; linarith only [he.1,hs.1])
    have both (i j) (h : D true i j = 9 ∨ D true i j = 18) :
        |dist (w i) (w j)^2-dist (step 0 i) (step 0 j)^2| ≤ L := by
      have ht : dist (f.v i-f.v j) (Q (step x i)-Q (step x j)) ≤ 2*ε := by
        rw [dist_eq_norm_sub,show f.v i-f.v j-(Q (step x i)-Q (step x j)) =
          (f.v i-(p+Q (step x i)))-(f.v j-(p+Q (step x j))) by abel]
        apply (norm_sub_le _ _).trans
        rw [← dist_eq_norm_sub,← dist_eq_norm_sub]
        linarith only [hQ i,hQ j]
      have hu : dist (Q (step x i)-Q (step x j)) (Q (step 0 i)-Q (step 0 j)) ≤ 0.00022 := by
        rw [← map_sub,← map_sub,Q.isometry.dist_eq,dist_eq_norm_sub,
          show step x i-step x j-(step 0 i-step 0 j) =
            (step x i-step 0 i)-(step x j-step 0 j) by abel]
        apply (norm_sub_le _ _).trans
        rw [← dist_eq_norm_sub,← dist_eq_norm_sub]
        linarith only [hx i,hx j]
      have hv : |‖f.v i-f.v j‖^2-‖Q (step x i)-Q (step x j)‖^2| ≤ 7*σ := by
        rw [← dist_eq_norm_sub,← dist_eq_norm_sub,Q.isometry.dist_eq]; exact hdist i j h
      have hb := correction hv ht hu
      rw [← dist_eq_norm_sub (Q (step 0 i)),Q.isometry.dist_eq] at hb
      rw [dist_eq_norm_sub,show w i-w j = f.v i-f.v j-(Q (step x i)-Q (step x j))+
        (Q (step 0 i)-Q (step 0 j)) by unfold w; abel]
      exact hb.trans_eq (by unfold L; ring)
    obtain ⟨T,hT⟩ := refit Q ⟨hn,hh⟩ (fun i => (small i).trans (by linarith [he.2])) radial both
    have ht (i) : dist (Q (step 0 i)) (T (step 0 i)) ≤ 3*(ε+337*L) := by
      linarith only [small i,hT i,dist_triangle_left (Q (step 0 i)) (T (step 0 i)) (w i),
        he.1,hn]
    refine ⟨T,fun i => ?_⟩
    have a := rotation_bound small_zero 0 1 6 (by decide) (by decide) (by decide)
      (ht _) (ht _) (ht _) (step x i-step 0 i)
    rw [← dist_eq_norm_sub (step x i)] at a
    have b := a.trans (mul_le_mul_of_nonneg_left (hx i)
      (by linarith [he.1] : 0 ≤ 10*(ε+337*L)))
    have eq : dist (f.v i) (p+T (step x i)) =
        ‖(w i-T (step 0 i)) + (Q (step x i-step 0 i)-T (step x i-step 0 i))‖ := by
      rw [dist_eq_norm_sub,map_sub,map_sub]
      congr 1
      unfold w; abel
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [← dist_eq_norm_sub,← dist_eq_norm_sub]
    have r := hT i
    unfold L at r b
    linarith only [he.1,hs.1,r,b]
  · obtain ⟨T,hT⟩ := f.start H s hp hd hx
    refine ⟨T,fun i => (hT i).trans ?_⟩
    unfold L at hh
    linarith only [hh,he.1,hs.1]

theorem relaxed_fit (H : Ground.L12) (s : Steep m n) (hp : p ∈ F) (hd : Clear n F p 17)
    (hx : NearShape x) (hs : 0 ≤ σ ∧ σ ≤ 0.00001)
    (fit : SquaredFit F p (a x^2) (inclineSq x) σ) :
    ∃ Q, f.Aligned x Q (12000*σ) := by
  obtain ⟨ε,hl,hu,⟨Q,hQ⟩,hb⟩ := f.best x _ (f.start H s hp hd hx)
  obtain ⟨T,hT⟩ := f.improve H s hp hd hx hs fit Q ⟨hl,hu⟩ hQ
  exact ⟨Q,fun i => (hQ i).trans (by linarith only [hb T _ hT,hs.1])⟩
end Mie.Star.Hex
