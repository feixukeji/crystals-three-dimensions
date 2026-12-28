import Mie.Align
noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E Rotation)
open Ground.Star
namespace Mie.Star
set_option maxHeartbeats 2000000

private lemma diff (a b c d : E) : dist (a-b) (c-d) ≤ dist a c + dist b d := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub,dist_eq_norm_sub,
    show a-b-(c-d) = a-c-(b-d) by abel]
  exact norm_sub_le _ _

private lemma onward {a b c A B : E} {t x y : ℝ} (r : dist c (a-b) ≤ 28*t)
    (ha : dist a A ≤ x) (hb : dist b B ≤ y) :
    dist c (A-B) ≤ 28*t+(x+y) :=
  (dist_triangle c (a-b) _).trans (add_le_add r ((diff _ _ _ _).trans (add_le_add ha hb)))

private lemma swap (a b c : E) : dist c (a-b) = dist b (a-c) := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub,show c-(a-b) = b-(a-c) by abel]

lemma Gram.position {h : Bool} {v : I → E} {t : ℝ} (g : Gram h v t) :
    ∃ Q : Rotation, ∀ i, dist (v i) (Q (std h i)) ≤ 112*t := by
  obtain ⟨Q,B,C,dB,dC,q⟩ := g.frame
  let a := v 0
  have t₀ := g.lo
  have da : dist (v 0) a ≤ 0 := (dist_self _).le
  have e₂ := onward (g.turn 1 0 2 6 (by cases h <;> decide)) dB da
  have e₅ := onward (g.turn 0 1 5 6 (by cases h <;> decide)) da dB
  have e₃ : dist (v 3) (v 2-v 1) ≤ 28*t := by
    cases h
    · exact g.turn 2 1 3 11 (by decide)
    · rw [swap]; exact g.turn 2 3 1 7 (by decide)
  have e₄ : dist (v 4) (v 5-v 0) ≤ 28*t := by
    cases h
    · exact g.turn 5 0 4 10 (by decide)
    · rw [swap]; exact g.turn 5 4 0 8 (by decide)
  have d₂ : dist (v 2) (B-a) ≤ 34*t := by linarith
  have d₅ : dist (v 5) (a-B) ≤ 34*t := by linarith
  have d₃ : dist (v 3) (-a) ≤ 68*t := by
    have h := onward e₃ d₂ dB
    rw [show B-a-B = -a by abel] at h; linarith
  have d₄ : dist (v 4) (-B) ≤ 62*t := by
    have h := onward e₄ d₅ da
    rw [show a-B-a = -B by abel] at h; linarith
  have d₇ : dist (v 7) (C-a) ≤ 82*t := by
    linarith only [onward (g.turn 6 0 7 1 (by cases h <;> decide)) dC da]
  have d₈ : dist (v 8) (C-B) ≤ 88*t := by
    linarith only [onward (g.turn 6 1 8 0 (by cases h <;> decide)) dC dB]
  let Z := if h then (2/3:ℝ) • (a+B) - C else -C
  let U := if h then Z-a else a-C
  let W := if h then Z-B else B-C
  have bottom : dist (v 9) Z ≤ 110*t ∧ dist (v 10) U ≤ 106*t ∧ dist (v 11) W ≤ 112*t := by
    cases h
    · simp only [Z,U,W,Bool.false_eq_true,↓reduceIte]
      have h₁ := onward (g.turn 0 6 10 1 (by decide)) da dC
      have h₂ := onward (g.turn 1 6 11 0 (by decide)) dB dC
      have h₃ := onward (g.turn 10 0 9 5 (by decide)) h₁ da
      rw [show a-C-a = -C by abel] at h₃
      exact ⟨by linarith,by linarith,by linarith⟩
    · have hx : dist ((2/3:ℝ) • (v 0+v 1)) ((2/3:ℝ) • (a+B)) ≤ 4*t := by
        unfold a
        rw [dist_smul₀,dist_add_left,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2/3)]
        linarith
      have z : dist (v 9) Z ≤ 78*t := by
        apply le_trans (dist_triangle _ _ _)
        exact (add_le_add g.cap ((diff _ _ _ _).trans (add_le_add hx dC))).trans (by linarith)
      exact ⟨by linarith,
        (onward (g.turn 9 0 10 1 (by decide)) z da).trans (by linarith),
        (onward (g.turn 9 1 11 0 (by decide)) z dB).trans (by linarith)⟩
  let targets : I → E := ![a,B,B-a,-a,-B,a-B,C,C-a,C-B,Z,U,W]
  have tab (i : I) : Q (std h i) = targets i := by
    cases h <;> fin_cases i <;>
      simp [std,Ground.site,fcc,targets,U,W,Z,a,q] <;> module
  refine ⟨Q,fun i => ?_⟩
  rw [tab]
  obtain ⟨db,du,dw⟩ := bottom
  simp at d₂ d₅ d₇ d₈
  fin_cases i <;> simp [targets] <;>
    linarith only [t₀,da,dB,dC,d₂,d₃,d₄,d₅,d₇,d₈,db,du,dw]
end Mie.Star
