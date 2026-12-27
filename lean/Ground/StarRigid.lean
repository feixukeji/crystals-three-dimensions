import Ground.ChartStar

noncomputable section
open scoped RealInnerProductSpace Classical
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {h : Bool} {v : I → E}

lemma Realizes.cap (r : Realizes true v) :
    v 9 = (2/3:ℝ) • (v 0 + v 1) - v 6 := by
  have g := (common (r.unit 0) (r.unit 1) (r.unit 6) (r.unit 9)
    (by linarith [r.edge 0 1 (by decide)]) (by linarith [r.far 6 9 (by decide)])
    (r.edge _ _ (by decide)) (r.edge _ _ (by decide))
    (r.edge _ _ (by decide)) (r.edge _ _ (by decide))).2
  rw [r.edge 0 1 (by decide)] at g
  rw [← g]
  module

lemma Realizes.aligned (r : Realizes h v) :
    ∃ Q : Rotation, ∀ i, v i = Q (std h i) := by
  obtain ⟨Q,e⟩ := makeFrame (r.unit 0) (r.unit 1) (r.unit 6)
    (r.edge 0 1 (by cases h <;> decide)) (r.edge 1 6 (by cases h <;> decide))
    (r.edge 0 6 (by cases h <;> decide))
  refine ⟨Q,?_⟩
  have h7 := r.altSub 6 0 7 1 8 (by cases h <;> decide)
  have h8 := r.altSub 6 1 8 0 7 (by cases h <;> decide)
  cases h
  · have h2 := r.altSub 1 0 2 6 11 (by decide)
    have h3 := r.altSub 2 1 3 11 7 (by decide)
    have h4 := r.altSub 3 2 4 7 9 (by decide)
    have h5 := r.altSub 4 3 5 9 8 (by decide)
    have h10 := r.altSub 0 6 10 1 5 (by decide)
    have h11 := r.altSub 1 6 11 0 2 (by decide)
    have h9 := r.altSub 10 0 9 5 11 (by decide)
    intro i
    fin_cases i <;> simp [std,site,fcc,h2,h3,h4,h5,h7,h8,h9,h10,h11,e] <;> module
  · have h2 := r.adjSub 1 0 2 6 9 (by decide)
    have h3 : v 3 = v 2 - v 1 := by
      rw [r.adjSub 2 3 1 7 10 (by decide)]; abel
    have h4 := r.adjSub 3 2 4 7 10 (by decide)
    have h5 : v 5 = v 4 - v 3 := by
      rw [r.adjSub 4 5 3 8 11 (by decide)]; abel
    have h10 := r.altSub 9 0 10 1 11 (by decide)
    have h11 := r.altSub 9 1 11 0 10 (by decide)
    intro i
    fin_cases i <;> simp [std,h2,h3,h4,h5,h7,h8,r.cap,h10,h11,e] <;> module

theorem rigid (r : Realizes h v) :
    ∃ Q : Rotation, Set.range v = Q '' FCCStar ∨ Set.range v = Q '' HCPStar := by
  obtain ⟨Q,t⟩ := r.aligned
  have s : Set.range v = Q '' Set.range (std h) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext t)
  exact ⟨Q,by cases h; exact Or.inl (by rw [s,FCC]); exact Or.inr (by rw [s,HCP])⟩

end Ground.Star
