import Mie.Metric

noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
variable {F : Finset E} {p y : E} {m n : ℝ}

lemma Deep.beyond (hd : Deep n F p 7) (H : Ground.L12) (s : Steep m n)
    (hp : p ∈ F) (hy : y ∈ F) (hl : 1.03 < dist p y) : 1.41 < dist p y := by
  by_contra! hh
  have lo : 1.259 ≤ dist p y := by
    have g := (hd.restrict p (r := 1.26) (by norm_num)).gap H s hp hy hl
    linarith [(delta_bounds s).2]
  have h₁ := hd.restrict p (r := 5) (by norm_num)
  obtain ⟨f⟩ := (hd.restrict p (r := 3) (by norm_num)).fan H s hp
  obtain ⟨i,h⟩ := f.support h₁ H s hp y (by linarith)
  have hi := f.radial i
  have h₂ : Deep n F (f.v i) 5 := hd.restrict _ (by linarith [hi.2.2])
  have h₃ : dist (f.v i) y < 1.259 := by
    nlinarith only [h,lo,hh,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hh)]
  have nb : Edge (f.v i) y := by
    refine ⟨fun he => hl.not_ge (he ▸ hi.2.2),?_⟩
    by_contra! h'
    have hw := (h₂.restrict (f.v i) (r := 1.26) (by norm_num)).gap H s hi.1 hy h'
    linarith [(delta_bounds s).2]
  obtain ⟨g⟩ := (h₂.restrict (f.v i) (r := 3) (by norm_num)).fan H s hi.1
  obtain ⟨a,ea⟩ := g.index hp hi.2.symm
  obtain ⟨b,eb⟩ := g.index hy nb
  rw [← ea,← eb] at hl hh
  exact (g.nonbond h₂ H s hi.1 hl).not_ge hh

theorem Deep.two_step (hd : Deep n F p 9) (H : Ground.L12) (s : Steep m n)
    (hp : p ∈ F) (hy : y ∈ F) (hl : 1.03 < dist p y) (hu : dist p y ≤ 1.90) :
    ∃ q ∈ first F p, y ∈ first F q := by
  have lo := (hd.restrict p (r := 7) (by norm_num)).beyond H s hp hy hl
  have h₁ := hd.restrict p (r := 5) (by norm_num)
  obtain ⟨f⟩ := (hd.restrict p (r := 3) (by norm_num)).fan H s hp
  obtain ⟨i,h⟩ := f.support h₁ H s hp y hu
  have hi := f.radial i
  have h₂ : Deep n F (f.v i) 7 := hd.restrict _ (by linarith [hi.2.2])
  have h₃ : dist (f.v i) y < 1.41 := by
    nlinarith only [h,lo,hu,mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr hu)]
  refine ⟨_,f.member i,(edge_first hy).mpr ⟨fun he => hl.not_ge (he ▸ hi.2.2),?_⟩⟩
  exact le_of_not_gt (fun h' => h₃.not_gt (h₂.beyond H s hi.1 hy h'))

theorem Deep.shell (hd : Deep n F p 9) (H : Ground.L12) (s : Steep m n)
    (hp : p ∈ F) (hy : y ∈ F) (hl : 1.03 < dist p y) (hu : dist p y ≤ 1.90) :
    ∃ d : ℕ, (d = 18 ∨ d = 24 ∨ d = 27) ∧
      |dist p y - Real.sqrt (d/9:ℝ)| ≤ 226*δ n := by
  obtain ⟨q,hq,hqy⟩ := hd.two_step H s hp hy hl hu
  have hm := (first_mem.mp hq).1.2
  have h₁ : Deep n F q 5 := hd.restrict _ (by linarith [(first_mem.mp hq).2])
  obtain ⟨g⟩ := (h₁.restrict q (r := 3) (by norm_num)).fan H s hm
  obtain ⟨a,ea⟩ := g.index hp (((edge_first hm).mp hq).symm)
  obtain ⟨b,eb⟩ := g.get hqy
  have t := delta_bounds s
  have e := g.compare h₁ H s hm ⟨t.1.le,t.2⟩ h₁.local_error a b
  rw [ea,eb] at e
  have u := Star.std_sq g.h a b
  have lo := (hd.restrict p (r := 7) (by norm_num)).beyond H s hp hy hl
  have lhs : 9 < D g.h a b := by
    have t' : (9:ℝ) < D g.h a b := by
      have hr : 1.4 ≤ dist (std g.h a) (std g.h b) := by linarith [abs_le.mp e]
      nlinarith
    exact_mod_cast t'
  have rhs : D g.h a b < 33 := by
    have t' : (D g.h a b : ℝ) < 33 := by
      have hr : dist (std g.h a) (std g.h b) ≤ 1.901 := by linarith [abs_le.mp e]
      nlinarith [dist_nonneg (x := std g.h a) (y := std g.h b)]
    exact_mod_cast t'
  refine ⟨D g.h a b,by have := (Star.dist_codes g.h a b).2; omega,?_⟩
  rw [← u,Real.sqrt_sq dist_nonneg]
  exact e
end Mie
