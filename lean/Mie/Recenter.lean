import Mie.Flags

noncomputable section
open scoped Classical
open Ground (E Rotation)
open Ground.Star Finset Real
namespace Mie
open Mie.Star Hcp
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {m n A Q t : ℝ} {F : Finset E} {p q : E} {U V : Rotation} {i : Index}

lemma step_mem (x : Shape) (j : I) : step x j ∈ P x := by
  simpa [changeSide] using (change_origin x j 0).mpr (P_zero x)

lemma step_close (h : nearBox A Q) (j : I) :
    0.999 ≤ ‖step (shape A Q) j‖ ∧ ‖step (shape A Q) j‖ ≤ 1.001 := by
  have u := abs_norm_sub_norm_le (step (shape A Q) j) (step 0 j)
  rw [step_unit,← dist_eq_norm_sub] at u
  constructor <;> linarith only [abs_le.mp (u.trans (step_near (small_box h) j))]

lemma dist_change {x y a b : E} :
    |dist x y-dist a b| ≤ dist x a + dist y b := by
  have t := abs_dist_sub_le x a y
  have u := abs_dist_sub_le y b a
  rw [dist_comm y a,dist_comm b a] at u
  rw [abs_le]; constructor <;> linarith only [abs_le.mp t,abs_le.mp u]

lemma detected_ren (s : Steep m n) (h : nearBox A Q) (hp : p ∈ F)
    (hd : Clear n F p 80) (g : Hex F p) (a : I → I)
    (ha : ∀ j, dist (g.v (a j)) (p+U (step (shape A Q) j)) ≤ 0.0001) :
    ∃ l, ren l 0 = a 0 ∧ ren l 1 = a 1 ∧ ren l 6 = a 6 := by
  have h₅ := hd.1.restrict p (r:=5) (by norm_num)
  obtain ⟨R,hR⟩ := canonical
  have c (j k : I) :
      |dist (std true (a j)) (std true (a k))-dist (std true j) (std true k)| ≤ 0.01 := by
    have t := g.compare h₅ Ground.l12 s hp
      ⟨(delta_bounds s).1.le,(delta_bounds s).2⟩ h₅.local_error (a j) (a k)
    rw [g.hex] at t
    have u := dist_change.trans (add_le_add (ha j) (ha k))
    rw [dist_add_left,U.isometry.dist_eq] at u
    have v := dist_change.trans (add_le_add (step_near (small_box h) j) (step_near (small_box h) k))
    rw [← hR j,← hR k,R.isometry.dist_eq] at v
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp t,abs_le.mp u,abs_le.mp v,(delta_bounds s).2]
  have d (j k) : D true (a j) (a k) = D true j k := by
    have b := c j k
    have bound (l r) : dist (std true l) (std true r) ≤ 2 := by
      linarith only [dist_le_norm_add_norm (std true l) (std true r),std_unit true l,std_unit true r]
    have e := mul_le_mul b (show |dist (std true (a j)) (std true (a k)) +
        dist (std true j) (std true k)| ≤ 4 by
      rw [abs_of_nonneg (by positivity)]; linarith [bound (a j) (a k),bound j k])
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul,mul_comm,← sq_sub_sq,std_sq,std_sq] at e
    have l : (D true (a j) (a k) : ℝ) < (D true j k:ℝ)+1 ∧
        (D true j k:ℝ) < (D true (a j) (a k) : ℝ)+1 := by constructor <;> linarith [abs_le.mp e]
    have r : D true (a j) (a k) < D true j k+1 ∧ D true j k < D true (a j) (a k)+1 :=
      by exact_mod_cast l
    omega
  have flat : ∀ i j : I, D true i j = 36 → i < 6 := by decide +kernel
  have b₀ := flat _ _ ((d 0 3).trans (by decide))
  have b₁ := flat _ _ ((d 1 4).trans (by decide))
  have u := (d 0 1).trans (show D true 0 1 = 9 by decide)
  have v := (d 0 6).trans (show D true 0 6 = 9 by decide)
  have w := (d 1 6).trans (show D true 1 6 = 9 by decide)
  have tri : ∀ i j k : I, i < 6 → j < 6 → D true i j = 9 → D true i k = 9 → D true j k = 9 →
      ¬k < 6 := by decide +kernel
  exact match_triple 3 _ (iff_of_true b₀ (by decide)) _ (iff_of_true b₁ (by decide))
    u _ (tri _ _ _ b₀ b₁ u v w) v w

namespace Frames
variable (f : Frames n A Q F) {l r : I}

def Compatible (t : ℝ) (i : Index) (p q : E) (l r : I) :=
  ∀ v, dist (orient i (f.axes l p) v) (f.axes r q v)*t ≤ 0.001*‖v‖

lemma align_at (s : Steep m n) (h : BoxMin m n A Q) (ha : Apart 0.99 F)
    (hp : p ∈ F) (ht : 1 ≤ t) (hd : Ready n A Q F p t)
    (hi : ‖point 0 i‖ ≤ 4*t) (eq : f.loc l p i = q) (hq : Ready n A Q F q t) :
    ∃ r, f.Compatible t i p q l r := by
  let x := shape A Q
  let U := f.axes l p
  let V := orient i U
  obtain ⟨a,b⟩ := f.match_point s h ha hp ht hd l (hi.trans (by linarith))
  rw [eq] at a b
  obtain ⟨g,hg⟩ := f.valid q a (hq.clear ht)
  obtain ⟨k,hk⟩ := f.fit hp (hd.clear ht) l
  have ch := (hd.chart s h ha hp ht k hk).1
  have fit (j : I) : ∃ y : I, dist (g.v y) (q+V (step x j)) ≤ 2*accuracy n A Q F p t := by
    have z₀ : ‖signed i (step x j)‖ ≤ 1.001 := by
      unfold signed; split <;> simpa using (step_close h.1 j).2
    have d : ‖point x i + signed i (step x j)‖ ≤ 6*t := by
      apply (norm_add_le _ _).trans
      unfold x at *
      linarith only [(norm_comparison h.1 i).2,hi,ht,z₀]
    obtain ⟨y,hy,e⟩ := ch _ (signed_mem x i (step_mem x j)) d
    have v : dist y (q+V (step x j)) ≤ 2*accuracy n A Q F p t := by
      unfold V U
      rw [orient_apply]
      rw [map_add,← add_assoc] at e
      have u := dist_triangle y (p+f.axes l p (point x i)+f.axes l p (signed i (step x j)))
        (q+f.axes l p (signed i (step x j)))
      rw [dist_add_right,dist_comm _ q] at u
      unfold x at *
      linarith only [b,e,u]
    have d₁ := abs_dist_sub_le y (q+V (step x j)) q
    rw [dist_comm y q,show dist (q+V (step x j)) q = ‖step x j‖ by
      rw [dist_eq_norm_sub,add_sub_cancel_left,V.norm_map]] at d₁
    have d₂ := abs_le.mp (d₁.trans v)
    have c : Edge q y := by
      have n : 0.999 ≤ ‖step x j‖ ∧ ‖step x j‖ ≤ 1.001 := step_close h.1 j
      exact ⟨dist_pos.mp (by linarith [hd.precise ht]),by linarith [hd.precise ht]⟩
    obtain ⟨y',rfl⟩ := g.toFan.index hy c
    exact ⟨y',v⟩
  choose j hj using fit
  obtain ⟨r,a₀,a₁,a₆⟩ := detected_ren s h.1 a (hq.clear ht) g j (U:=V)
    (fun k => (hj k).trans (by linarith only [hd.precise ht]))
  let ε := accuracy n A Q F p t + accuracy n A Q F q t
  have ep (u : E) : 0 ≤ accuracy n A Q F u t := by unfold accuracy; positivity
  have d (a : I) (he : ren r a = j a) :
      dist (V (step x a)) (f.axes r q (step x a)) ≤ 3*ε := by
    have w := (hg r a).trans (hq.star ht)
    rw [he] at w
    rw [← dist_add_left q]
    exact (dist_triangle_left _ _ _).trans ((add_le_add (hj a) w).trans (by
      unfold ε; linarith [ep p,ep q]))
  refine ⟨r,fun v => ?_⟩
  have z := rotation_bound (small_box h.1) 0 1 6 (by decide) (by decide) (by decide)
    (d _ a₀) (d _ a₁) (d _ a₆) v
  have l₀ : ε*t ≤ 0.000008 := by unfold ε; linarith only [hd.fine ht,hq.fine ht]
  exact (mul_le_mul_of_nonneg_right z (by linarith : 0 ≤ t)).trans
    (by linarith only [mul_le_mul_of_nonneg_right l₀ (norm_nonneg v),norm_nonneg v])
end Frames
end Mie
