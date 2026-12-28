import Mie.Transport
import Mie.Rigidity

/-! Finite-radius chart by descent towards the target in the reference
lattice. The allowed position error grows quadratically with the radius.
There is no assumption that the physical sample has a global labeling. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Ground (E Rotation)
open Ground.Star Finset
namespace Mie.Star
set_option maxHeartbeats 900000

variable {m n R ε : ℝ} {p q : E} {F : Finset E} {x : Shape}

lemma nearer (hx : SmallShape x) {y : E} (hy : 0.9 ≤ ‖y‖) :
    ∃ i, dist y (step x i) ≤ ‖y‖-0.15 := by
  obtain ⟨U,hU⟩ := canonical
  obtain ⟨i,hi⟩ := support (U.symm y) true
  rw [U.symm.norm_map,← U.inner_map_map,U.apply_symm_apply,hU] at hi
  have hr : (1.4142:ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have u := mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg 2)
  rw [← mul_assoc,← sq,Real.sq_sqrt (by norm_num)] at u
  have hd : dist y (step 0 i) ≤ ‖y‖ - 0.151 := by
    apply (sq_le_sq₀ dist_nonneg (by linarith)).mp
    rw [dist_eq_norm_sub,norm_sub_sq_real,step_unit]
    linarith only [hy,u,mul_le_mul_of_nonneg_right hr (norm_nonneg y)]
  refine ⟨i,(dist_triangle _ (step 0 i) _).trans ?_⟩
  rw [dist_comm (step 0 i)]
  linarith only [hd,step_near hx i]

lemma side_iso (i : I) (y z : E) :
    dist (step x i + changeSide i y) (step x i + changeSide i z) = dist y z := by
  rw [dist_add_left]
  unfold changeSide
  split <;> simp

def Region (n : ℝ) (F : Finset E) (p : E) (R : ℝ) (x : Shape) (ε : ℝ) :=
  Clear n F p (R+17) ∧ ∀ q ∈ around F p R, ∀ f : Hex F q, ∃ Q, f.Aligned x Q ε

lemma Region.restrict (h : Region n F p R x ε) {r : ℝ} (e : dist p q + r ≤ R) :
    Region n F q r x ε := by
  refine ⟨h.1.restrict _ (by linarith),fun y hy => h.2 y ?_⟩
  obtain ⟨hm,hu⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hm,by linarith [dist_triangle p q y]⟩

def reach (k : ℕ) : ℝ := 0.9+0.15*k
def travel (k : ℕ) : ℝ := 1.03*k
def drift (k : ℕ) (ε : ℝ) : ℝ := ((k:ℝ)^2+18*k)*ε

lemma drift_nn (k : ℕ) (ht : 0 ≤ ε) : 0 ≤ drift k ε := by unfold drift; positivity

theorem Region.trace (H : Ground.L12) (s : Steep m n) (hx : SmallShape x) (he : 0 ≤ ε)
    (k : ℕ) (hd : Region n F p (travel k) x ε) (hp : p ∈ F)
    (f : Hex F p) (Q : Rotation) (hQ : f.Aligned x Q ε) (y : E) (hy : ‖y‖ ≤ reach k) :
    ∃ z ∈ P x, ∃ q ∈ F, dist y z ≤ 0.9 ∧ dist q (p+Q z) ≤ drift k ε := by
  induction k generalizing p Q y with
  | zero =>
    exact ⟨0,P_zero x,p,hp,by simpa [reach] using hy,by simp [drift]⟩
  | succ k ih =>
    by_cases h : ‖y‖ ≤ 0.9
    · exact ⟨0,P_zero x,p,hp,by simpa,by simpa using drift_nn (k+1) he⟩
    obtain ⟨i,hi⟩ := nearer hx (le_of_not_ge h)
    have ha := f.radial i
    have hd' : Region n F (f.v i) (travel k) x ε :=
      hd.restrict (by unfold travel; push_cast; linarith [ha.2.2])
    have hc : Clear n F p 17 :=
      hd.1.restrict p (by rw [dist_self]; unfold travel; linarith [(Nat.cast_nonneg (α := ℝ) (k+1))])
    obtain ⟨g,hg⟩ := f.continueAt i H s hp hc
    obtain ⟨T,hT⟩ := hd'.2 _ (mem_filter.mpr ⟨ha.1,by rw [dist_self]; unfold travel; positivity⟩) g
    let t := changeSide i (y-step x i)
    have et : step x i + changeSide i t = y := by
      unfold t changeSide; split <;> abel
    have ht : ‖t‖ ≤ reach k := by
      have ee : ‖t‖ = dist y (step x i) := by
        unfold t changeSide; split <;> simp [dist_eq_norm_sub,norm_sub_rev (step x i) y]
      unfold reach at *
      push_cast at hy
      linarith
    obtain ⟨z,hz,q,hq,dy,dp⟩ := ih hd' ha.1 g T hT t ht
    refine ⟨_,(change_origin x i z).mpr hz,q,hq,?_,?_⟩
    · rw [← et,side_iso]; exact dy
    · have nz : ‖z‖ ≤ reach k + 0.9 := by
        have a := norm_sub_norm_le z t
        rw [← dist_eq_norm_sub,dist_comm] at a
        linarith
      rw [map_add,← add_assoc,← switch_apply]
      apply (dist_triangle _ (f.v i + T z) _).trans
      apply (add_le_add dp (dist_add_add_le _ _ _ _)).trans
      rw [dist_comm (T z)]
      have hb := hg.frames hx hQ hT z
      have hu := mul_le_mul_of_nonneg_left nz (by positivity : 0 ≤ 10*ε)
      unfold reach at hu
      unfold drift
      push_cast
      linarith only [hQ i,hb,hu,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he]

def Matched (F : Finset E) (p : E) (x : Shape) (Q : Rotation) (R e : ℝ) :=
  (∀ y ∈ P x, ‖y‖ ≤ R → ∃ q ∈ F, dist q (p+Q y) ≤ e) ∧
  (∀ q ∈ F, dist p q ≤ R → ∃ y ∈ P x, dist q (p+Q y) ≤ e)

theorem Region.chart (H : Ground.L12) (s : Steep m n) (hx : SmallShape x) (he : 0 ≤ ε)
    (k : ℕ) (hd : Region n F p (travel k) x ε) (hp : p ∈ F)
    (f : Hex F p) (Q : Rotation) (hQ : f.Aligned x Q ε) (ha : Apart 0.99 F)
    (hs : drift k ε < 0.09) :
    Matched F p x Q (reach k) (drift k ε) := by
  have tx := Region.trace H s hx he k hd hp f Q hQ
  constructor
  · intro y hm hy
    obtain ⟨z,hz,q,hq,dy,dp⟩ := tx y hy
    have e : y = z := by
      by_contra ne
      have hl := P_dist hm hz ne
      exact (lt_min (by linarith [(abs_le.mp hx.1).1] : 0.9 < a x)
        (by linarith [(abs_le.mp hx.2).1] : 0.9 < b x)).not_ge (hl.trans dy)
    exact ⟨q,hq,e.symm ▸ dp⟩
  · intro q hq h
    let y := Q.symm (q-p)
    have ey : p+Q y = q := by simp [y]
    obtain ⟨z,hz,r,hr,dy,dp⟩ := tx y (by simpa [y,← dist_eq_norm_sub,dist_comm q p] using h)
    have e : q = r := by
      by_contra ne
      have dt := dist_triangle_right q r (p+Q z)
      rw [← Q.isometry.dist_eq,← dist_add_left p,ey] at dy
      linarith only [ha hq hr ne,dy,dt,dp,hs]
    exact ⟨z,hz,e.symm ▸ dp⟩

theorem Matched.exact_patch {Q : Rotation} {r : ℝ}
    (h : Matched F p x Q R 0) (hr : r ≤ R) : Fits x r (patch F p r) Q := by
  apply (fits_iff _).mpr
  intro y hy
  constructor
  · intro hm
    obtain ⟨q,hq,he⟩ := h.1 y hm (hy.trans hr)
    exact dist_le_zero.mp he ▸ hq
  · intro hm
    obtain ⟨z,hz,he⟩ := h.2 _ hm (by simpa [dist_eq_norm_sub] using hy.trans hr)
    have e := Q.injective (add_left_cancel (dist_le_zero.mp he))
    exact e.symm ▸ hz

end Mie.Star
