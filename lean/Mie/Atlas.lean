import Mie.Weights

noncomputable section
open scoped Classical
open Ground (E Rotation)
open Finset Real
namespace Mie
open Mie.Star Hcp
set_option maxHeartbeats 1150000
variable {m n A Q t : ℝ} {F : Finset E} {p q : E} {U : Rotation}

def Framed (n A Q : ℝ) (F : Finset E) (p : E) (U : Rotation) :=
  ∃ f : Hex F p, f.Aligned (shape A Q) U (12000*√(weightedWork n A Q F p))

lemma small_box (h : nearBox A Q) : SmallShape (shape A Q) := by
  obtain ⟨ha,hb⟩ := shape_sq h
  obtain ⟨_,_,_,_⟩ := h
  have h₁ := a_pos (shape A Q)
  have h₂ := b_pos (shape A Q)
  rw [SmallShape,abs_le,abs_le]; constructor <;> constructor <;> nlinarith

def workMass (n A Q : ℝ) (F : Finset E) (p : E) (R : ℝ) :=
  ∑ q ∈ around F p R, work n A Q F q

lemma mass_nn (n A Q : ℝ) (F : Finset E) (p : E) (R : ℝ) : 0 ≤ workMass n A Q F p R :=
  sum_nonneg fun _ _ => work_nn _ _ _ _ _

lemma mass_mono {r R : ℝ} (h : dist p q + r ≤ R) :
    workMass n A Q F q r ≤ workMass n A Q F p R := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => work_nn _ _ _ _ _)
  intro z hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz).1,by linarith [(mem_filter.mp hz).2,dist_triangle p q z]⟩

lemma mass_frame (s : Steep m n) (h : BoxMin m n A Q) (hp : p ∈ F)
    (hd : Clear n F p 17) (f : Hex F p) :
    ∃ U, f.Aligned (shape A Q) U (12000*√(workMass n A Q F p 2)) := by
  let w := workMass n A Q F p 2
  have hw : 0 ≤ w := mass_nn _ _ _ _ _ _
  let σ := min 0.00001 (√w)
  have fit : SquaredFit F p A Q σ := by
    intro y hy z hz
    apply le_min ((work_fit s h (hd.1.restrict p (by norm_num)) y hy z hz).trans (min_le_left _ _))
    apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    rw [sq_abs,sq_sqrt hw]
    have d := hd.1 _ (mem_filter.mpr ⟨(mem_filter.mp hy).1,by linarith [(mem_filter.mp hy).2]⟩)
    apply le_trans _ (single_le_sum (fun r _ => work_nn n A Q F r) hy)
    rw [work,ite_eq_left d]
    exact single_le_sum (f:=fun z => (dist y z^2-targetSq F A Q y z)^2) (fun _ _ => sq_nonneg _) hz
  have hs : 0 ≤ σ ∧ σ ≤ 0.00001 := ⟨le_min (by norm_num) (sqrt_nonneg _),min_le_left _ _⟩
  have a₀ := shape_sq h.1
  have h₀ : inclineSq (shape A Q) = Q := by unfold inclineSq; rw [a₀.1,a₀.2]; ring
  obtain ⟨U,hU⟩ := f.relaxed_fit Ground.l12 s hp hd (box_near h.1) hs
    (by rw [a₀.1,h₀]; exact fit)
  exact ⟨U,fun i => (hU i).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))⟩

lemma local_frame (s : Steep m n) (h : BoxMin m n A Q) (ht : 1 ≤ t) (hp : q ∈ F)
    (hd : Clear n F q 17) (hq : dist p q ≤ 19*t) (f : Hex F q) :
    ∃ U, f.Aligned (shape A Q) U (12000*(t^6*√(weightedWork n A Q F p))) := by
  have l : workMass n A Q F q 2 ≤ weightedWork n A Q F p * t^12 :=
    (mass_mono (n:=n) (A:=A) (Q:=Q) (F:=F)
      (by linarith : dist p q + 2 ≤ 40*t)).trans (spread_ball (work_nn _ _ _ _) ht p)
  obtain ⟨U,hU⟩ := mass_frame s h hp hd f
  have b : √(workMass n A Q F q 2) ≤ t^6*√(weightedWork n A Q F p) := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,sq_sqrt (mass_nn _ _ _ _ _ _),sq_sqrt (weighted_nn _ _ _ _ _),← pow_mul,mul_comm]
    exact l
  exact ⟨U,fun i => (hU i).trans (mul_le_mul_of_nonneg_left b (by norm_num))⟩

lemma framed_exists (s : Steep m n) (h : BoxMin m n A Q) (hp : p ∈ F) (hd : Clear n F p 80) :
    ∃ U, Framed n A Q F p U := by
  obtain ⟨g,hg⟩ := hd.fan (by norm_num) Ground.l12 s hp
  let f : Hex F p := ⟨g,hg⟩
  obtain ⟨U,hU⟩ := local_frame s h le_rfl hp (hd.restrict p (by norm_num)) (p:=p) (by norm_num) f
  exact ⟨U,f,by simpa using hU⟩

def tolerance (n A Q : ℝ) (F : Finset E) (p : E) (t : ℝ) :=
  1e7*t^8*√(weightedWork n A Q F p)

lemma Active.tolerance_le (h : Active n A Q F p t) (ht : 1 ≤ t) :
    tolerance n A Q F p t ≤ 0.0001 := by
  unfold tolerance; linarith only [h.small ht]

theorem Active.chart (u : Active n A Q F p t) (s : Steep m n) (h : BoxMin m n A Q)
    (ha : Apart 0.99 F) (hp : p ∈ F) (hf : Framed n A Q F p U) (ht : 1 ≤ t) :
    Matched F p (shape A Q) U (2.1*t) (tolerance n A Q F p t) := by
  let k := ⌊18*t⌋₊
  let w := √(weightedWork n A Q F p)
  let ε := 12000*(t^6*w)
  have hw : 0 ≤ w := sqrt_nonneg _
  have he : 0 ≤ ε := by unfold ε; positivity
  have hk : (k:ℝ) ≤ 18*t := Nat.floor_le (by linarith)
  have hl : 2.1*t ≤ reach k := by
    have b : 18*t < (k:ℝ)+1 := Nat.lt_floor_add_one _
    unfold reach; linarith
  have hu : travel k ≤ 19*t := by unfold travel; linarith
  have hr : Region n F p (travel k) (shape A Q) ε := by
    have d := u.clear ht
    refine ⟨d.restrict p (by rw [dist_self]; linarith),fun q hq f =>
      local_frame s h ht (mem_filter.mp hq).1 (d.restrict q (by linarith [(mem_filter.mp hq).2]))
        ((mem_filter.mp hq).2.trans hu) f⟩
  have d : drift k ε ≤ tolerance n A Q F p t := by
    have h₁ : (k:ℝ)^2+18*k ≤ 648*t^2 := by
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2]
    have b := mul_le_mul_of_nonneg_right h₁ he
    unfold drift tolerance
    unfold ε w at *
    linarith only [b,mul_nonneg (pow_nonneg (by linarith : 0 ≤ t) 8) hw]
  obtain ⟨f,hf⟩ := hf
  have hv : f.Aligned (shape A Q) U ε := fun i => (hf i).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw (one_le_pow₀ ht)) (by norm_num))
  obtain ⟨b,c⟩ := Region.chart Ground.l12 s (small_box h.1) he k hr hp f U hv ha
    (d.trans_lt ((u.tolerance_le ht).trans_lt (by norm_num)))
  constructor
  · intro y hy hb
    obtain ⟨q,hq,e⟩ := b y hy (hb.trans hl)
    exact ⟨q,hq,e.trans d⟩
  · intro q hq hy
    obtain ⟨y,h,e⟩ := c q hq (hy.trans hl)
    exact ⟨y,h,e.trans d⟩

def locate (F : Finset E) (p : E) (x : Shape) (U : Rotation) (i : Index) :=
  if h : ∃ q ∈ F, dist q (p+U (point x i)) ≤ 0.0001 then h.choose else p

lemma locate_eq {x : Shape} {i : Index} (ha : Apart 0.99 F)
    (hq : q ∈ F) (ht : dist q (p+U (point x i)) ≤ 0.0001) :
    locate F p x U i = q := by
  have h : ∃ y ∈ F, dist y (p+U (point x i)) ≤ 0.0001 := ⟨q,hq,ht⟩
  rw [locate,dite_eq_left h]
  by_contra he
  linarith only [ha h.choose_spec.1 hq he,ht,h.choose_spec.2,
    dist_triangle_right h.choose q (p+U (point x i))]

def scale (i : Index) := max 1 (‖point 0 i‖/2)

lemma norm_comparison (h : nearBox A Q) (i : Index) :
    0.999*‖point 0 i‖ ≤ ‖point (shape A Q) i‖ ∧ ‖point (shape A Q) i‖ ≤ 1.001*‖point 0 i‖ := by
  have ha : (0:ℝ) ≤ hor i := by exact_mod_cast hor_nn i
  have hb : (0:ℝ) ≤ ver i := by exact_mod_cast ver_nn i
  have hu : lensq A Q i ≤ 1.001*‖point 0 i‖^2 := by
    obtain ⟨_,_,_,_⟩ := h
    unfold lensq
    linarith only [ideal_sq i,mul_le_mul_of_nonneg_right (by linarith : A ≤ 1.001) ha,
      mul_le_mul_of_nonneg_right (by linarith : (3*Q-A)/2 ≤ 1.001) hb]
  constructor <;> apply (sq_le_sq₀ (by positivity) (by positivity)).mp <;>
    linarith only [hu,comparison h i,actual h i,sq_nonneg ‖point 0 i‖]

lemma scale_one (i : Index) : 1 ≤ scale i := le_max_left _ _
lemma scale_upper (i : Index) : ‖point 0 i‖ ≤ 2*scale i := by
  linarith only [show ‖point 0 i‖/2 ≤ scale i from le_max_right _ _]

lemma Active.located {i : Index} (u : Active n A Q F p (scale i)) (s : Steep m n)
    (h : BoxMin m n A Q) (ha : Apart 0.99 F) (hp : p ∈ F) (hf : Framed n A Q F p U) :
    locate F p (shape A Q) U i ∈ F ∧
    dist (locate F p (shape A Q) U i) (p+U (point (shape A Q) i)) ≤ tolerance n A Q F p (scale i) := by
  have t := u.chart s h ha hp hf (scale_one i)
  obtain ⟨q,hq,b⟩ := t.1 _ (point_mem _ i)
    (by linarith [(norm_comparison h.1 i).2,scale_upper i,scale_one i])
  rw [locate_eq ha hq (b.trans (u.tolerance_le (scale_one i)))]
  exact ⟨hq,b⟩

end Mie
