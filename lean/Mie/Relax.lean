import Mie.Imports
import Mie.Axial
noncomputable section
open scoped Classical
open Ground Real
namespace Mie.Hcp

variable {m n A Q : ℝ}
def domain : Set (ℝ × ℝ) := {z | nearBox z.1 z.2}

lemma domain_compact : IsCompact domain := by
  have he : domain = Set.Icc (0.9999:ℝ) 1.0001 ×ˢ Set.Icc (0.9999:ℝ) 1.0001 := by
    ext z
    simp only [domain,nearBox,Set.mem_ofPred_eq,Set.mem_prod,Set.mem_Icc,and_assoc]
  rw [he]
  exact isCompact_Icc.prod isCompact_Icc

def origin : Index := (false,0)
@[simp] lemma point_zero (x : Shape) : point x origin = 0 := by
  simp [point,node,origin]

lemma unit_le (i : Index) (hi : i ≠ origin) : 1 ≤ ‖point 0 i‖ := by
  have h : point 0 i ≠ point 0 origin := (point_inj _).ne hi
  rw [point_zero] at h
  simpa [a,b] using P_dist (point_mem _ _) (P_zero _) h

lemma term_continuous (m n : ℝ) (i : Index) :
    ContinuousOn (fun z : ℝ × ℝ => term m n (shape z.1 z.2) i) domain := by
  by_cases he : i = origin
  · subst i; simp only [term,point_zero]; exact continuousOn_const
  have hc : Continuous (fun z : ℝ × ℝ => lensq z.1 z.2 i) := by
    unfold lensq; fun_prop
  have h : ContinuousOn (fun z : ℝ × ℝ => W m n (lensq z.1 z.2 i)) domain := by
    intro z hz
    have h₁ : 0 < lensq z.1 z.2 i := by nlinarith [unit_le i he,comparison hz i]
    exact ((slope_deriv m n h₁).continuousAt.comp (f := fun z : ℝ × ℝ => lensq z.1 z.2 i) hc.continuousAt).continuousWithinAt
  exact h.congr fun z hz => term_eq m n hz i

def major (m n : ℝ) := (n*(0.9:ℝ)^(-m) + m*(0.9:ℝ)^(-n))/(m-n)

lemma major_bound (s : Steep m n) (h : nearBox A Q) (i : Index) :
    ‖term m n (shape A Q) i‖ ≤ major m n * ‖term m n 0 i‖ := by
  by_cases hi : i = origin
  · subst i
    simp [term,V,zero_rpow (neg_ne_zero.mpr s.mpos.ne'),zero_rpow (neg_ne_zero.mpr s.npos.ne')]
  let r := ‖point 0 i‖
  let y := ‖point (shape A Q) i‖
  have hr : 1 ≤ r := unit_le i hi
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hy : 0.9*r ≤ y := by
    have t := comparison h i
    rw [← actual h i] at t
    change 0.999*r^2 ≤ y^2 at t
    nlinarith [show 0 ≤ y from norm_nonneg _]
  have bound (k : ℝ) (hk : n ≤ k) : y^(-k) ≤ 0.9^(-k) * ‖term m n 0 i‖ := by
    have ht := rpow_le_rpow_of_nonpos (by positivity) hy (by linarith [s.npos] : -k ≤ 0)
    rw [mul_rpow (by norm_num) hp.le] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply (rpow_le_rpow_of_exponent_le hr (neg_le_neg hk)).trans
    rw [Real.norm_eq_abs,term]
    exact le_trans (le_neg.mpr (attraction s hr)) (neg_le_abs _)
  have hd := sub_pos.mpr s.1
  change ‖(n*y^(-m) - m*y^(-n))/(m-n)‖ ≤ _
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hd,major,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [add_mul,mul_assoc,mul_assoc m]
  have hm := s.mpos
  have hn := s.npos
  have hv : 0 < y := (mul_pos (by norm_num) hp).trans_le hy
  apply le_trans (abs_sub _ _)
  rw [abs_of_pos (by positivity : 0 < n*y^(-m)),abs_of_pos (by positivity : 0 < m*y^(-n))]
  exact add_le_add (mul_le_mul_of_nonneg_left (bound m s.1.le) hn.le)
    (mul_le_mul_of_nonneg_left (bound n le_rfl) hm.le)

theorem energy_continuous (s : Steep m n) :
    ContinuousOn (fun z : ℝ × ℝ => e m n (shape z.1 z.2)) domain := by
  have hu := (series s 0).summable.norm.mul_left (major m n)
  have hc := continuousOn_tsum (term_continuous m n) hu (fun i _ hz => major_bound s hz i)
  refine (hc.div_const 2).congr ?_
  intro z _
  dsimp only
  rw [(series s _).tsum_eq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem box_minimum (s : Steep m n) : ∃ A Q, BoxMin m n A Q := by
  obtain ⟨⟨A,Q⟩,h,hmin⟩ := domain_compact.exists_isMinOn ⟨(1,1),ideal_box⟩ (energy_continuous s)
  exact ⟨A,Q,h,fun U V h => hmin (a := (U,V)) h⟩

theorem box_relaxation (s : Steep m n) :
    ∃ A Q, BoxMin m n A Q ∧ b (shape A Q) < a (shape A Q) ∧
      e m n (shape A Q) < e m n 0 ∧ Attained m n (shape A Q) := by
  obtain ⟨A,Q,h⟩ := box_minimum s
  refine ⟨A,Q,h,h.axial s,?_,attained s _⟩
  rw [← shape_unit]
  apply lt_of_le_of_ne (h.2 _ _ ideal_box)
  intro he
  have u : BoxMin m n 1 1 := ⟨ideal_box,fun a q h' => he.ge.trans (h.2 a q h')⟩
  exact u.not_equal s
end Mie.Hcp
