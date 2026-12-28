import Mie.Imports
import Mie.Enclosure

/-! Exact stationarity for independent strains. The origin always
contributes zero, including for nonintegral exponents. -/
noncomputable section
open scoped Classical
open Ground (E)
open Real Filter Topology
namespace Mie.Hcp
variable {m n A Q : ℝ}

def rate (α β : ℝ) (i : Index) := (α * hor i + β * ver i)/9

lemma rate_bound (α β : ℝ) (i : Index) :
    |rate α β i| ≤ (|α|+|β|)*‖point 0 i‖^2 := by
  have ha : (0:ℝ) ≤ hor i := by exact_mod_cast hor_nn i
  have hb : (0:ℝ) ≤ ver i := by exact_mod_cast ver_nn i
  rw [rate,abs_div,abs_of_pos (by norm_num : (0:ℝ)<9),div_le_iff₀ (by norm_num : (0:ℝ)<9)]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  have h := ideal_sq i
  rw [show (|α|+|β|)*‖point 0 i‖^2*9 =
      (|α|+|β|)*(9*‖point 0 i‖^2) by ring,h]
  linarith only [mul_nonneg (abs_nonneg α) hb,mul_nonneg (abs_nonneg β) ha]

private lemma bound_term (s : Steep m n) (h : nearBox A Q) {k : ℝ} (hk : n ≤ k)
    (i : Index) (hi : i ≠ origin) :
    (lensq A Q i)^(-(k/2)) ≤ 0.999^(-(k/2))*‖term m n 0 i‖ := by
  have hr := unit_le i hi
  have hp := zero_lt_one.trans_le hr
  have ht := rpow_le_rpow_of_nonpos (by positivity) (comparison h i)
    (by linarith [s.npos] : -(k/2) ≤ 0)
  rw [mul_rpow (by norm_num) (sq_nonneg _),← rpow_two,← rpow_mul hp.le,
      show (2:ℝ) * -(k/2) = -k by ring] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (rpow_le_rpow_of_exponent_le hr (neg_le_neg hk)).trans
  rw [Real.norm_eq_abs,term]
  exact le_trans (le_neg.mpr (attraction s hr)) (neg_le_abs _)

def stressBound (m n α β : ℝ) :=
  coef m n * (0.999^(-(n/2))+0.999^(-(m/2))) * (2 * (|α|+|β|))

lemma stress_bound (s : Steep m n) (h : nearBox A Q) (α β : ℝ) (i : Index) :
    ‖slopeV m n (lensq A Q i)*rate α β i‖ ≤ stressBound m n α β * ‖term m n 0 i‖ := by
  have hp := coef_pos s
  by_cases hi : i = origin
  · subst i
    have e : rate α β origin = 0 := by simp [rate,hor,ver,parity,origin]
    rw [e,mul_zero,norm_zero]
    unfold stressBound
    positivity
  let z := lensq A Q i
  have hr := unit_le i hi
  have hl : 0.999*‖point 0 i‖^2 ≤ z := comparison h i
  have hz : 0 < z := by nlinarith
  have e : slopeV m n z * rate α β i =
      coef m n * (z^(-(n/2))-z^(-(m/2))) * (rate α β i / z) := by
    rw [slopeV,show -(m/2) = -(n/2) + -((m-n)/2) by ring,rpow_add hz]
    ring
  change ‖slopeV m n z * rate α β i‖ ≤ _
  rw [e,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hp]
  have d : |z^(-(n/2))-z^(-(m/2))| ≤
      (0.999^(-(n/2))+0.999^(-(m/2)))*‖term m n 0 i‖ := by
    apply le_trans (abs_sub _ _)
    rw [abs_of_pos (rpow_pos_of_pos hz _),abs_of_pos (rpow_pos_of_pos hz _),add_mul]
    exact add_le_add (bound_term s h le_rfl _ hi) (bound_term s h s.1.le _ hi)
  have v : |rate α β i/z| ≤ 2*(|α|+|β|) := by
    rw [abs_div,abs_of_pos hz,div_le_iff₀ hz]
    apply le_trans (rate_bound α β i)
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left d hp.le) v (abs_nonneg _) (by positivity)).trans_eq
    (by unfold stressBound; ring)

lemma stress_zero (s : Steep m n) (h : BoxMin m n A Q) (α β : ℝ) :
    HasSum (fun i => slopeV m n (lensq A Q i) * rate α β i) 0 := by
  let U := fun t : ℝ => A+t*α
  let T := fun t : ℝ => Q+t*((α+2*β)/3)
  obtain ⟨l,r,b,c⟩ := h.inside s
  have hu : Continuous U := by unfold U; fun_prop
  have hv : Continuous T := by unfold T; fun_prop
  have nb : ∀ᶠ t in 𝓝 (0:ℝ), nearBox (U t) (T t) := by
    have p := hu.continuousAt.eventually (Ioo_mem_nhds
      (show 0.9999 < U 0 by simpa [U]) (show U 0 < 1.0001 by simpa [U]))
    have q := hv.continuousAt.eventually (Ioo_mem_nhds
      (show 0.9999 < T 0 by simpa [T]) (show T 0 < 1.0001 by simpa [T]))
    filter_upwards [p,q] with t a b
    exact ⟨a.1.le,a.2.le,b.1.le,b.2.le⟩
  obtain ⟨a,ha,hb⟩ := Metric.eventually_nhds_iff.mp nb
  let J := Metric.ball (0:ℝ) a
  have ho : (0:ℝ) ∈ J := Metric.mem_ball_self ha
  have hm (t) (ht : t ∈ J) : nearBox (U t) (T t) := hb (Metric.mem_ball.mp ht)
  let f := fun (i : Index) (t : ℝ) => W m n (lensq A Q i + t*rate α β i)
  let g := fun (i : Index) (t : ℝ) => slopeV m n (lensq (U t) (T t) i)*rate α β i
  have len (i : Index) (t) : lensq (U t) (T t) i = lensq A Q i + t*rate α β i := by
    unfold U T rate lensq; ring
  have eq (t) (ht : t ∈ J) (i : Index) :
      f i t = term m n (shape (U t) (T t)) i := by rw [term_eq m n (hm t ht),len]
  have der (i t) (ht : t ∈ J) : HasDerivAt (f i) (g i t) t := by
    by_cases h' : i = origin
    · subst i
      have e : rate α β origin = 0 := by simp [rate,hor,ver,parity,origin]
      simp only [f,g,e,mul_zero,add_zero]
      exact hasDerivAt_const _ _
    have pos : 0 < lensq (U t) (T t) i := by nlinarith [unit_le i h',comparison (hm t ht) i]
    unfold g
    rw [len] at pos ⊢
    have d := ((hasDerivAt_id' t).mul_const (rate α β i)).const_add (lensq A Q i)
    rw [one_mul] at d
    exact (slope_deriv m n pos).comp t d
  have sm := (series s 0).summable.norm.mul_left (stressBound m n α β)
  have sb (i t) (ht : t ∈ J) : ‖g i t‖ ≤ stressBound m n α β * ‖term m n 0 i‖ :=
    stress_bound s (hm t ht) α β i
  have sf : Summable (fun i => f i 0) := ((series s _).summable.congr (fun i => (eq 0 ho i).symm))
  have dv := hasDerivAt_tsum_of_isPreconnected sm Metric.isOpen_ball
    (convex_ball (0:ℝ) a).isPreconnected der sb ho sf ho
  have fe (t) (ht : t ∈ J) : (∑' i, f i t) = 2*e m n (shape (U t) (T t)) :=
    (tsum_congr (eq t ht)).trans (series s _).tsum_eq
  have mn : IsLocalMin (fun t => ∑' i, f i t) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) ha] with t ht
    change (∑' i, f i 0) ≤ ∑' i, f i t
    rw [fe _ ho,fe _ ht,show U 0 = A by simp [U],show T 0 = Q by simp [T]]
    exact mul_le_mul_of_nonneg_left (h.2 _ _ (hm t ht)) (by norm_num)
  have summable : Summable (fun i => g i 0) := sm.of_norm_bounded (fun i => sb i 0 ho)
  have lim := summable.hasSum
  rw [mn.hasDerivAt_eq_zero dv] at lim
  simpa [g,U,T] using lim

/-- Coordinates α,β are velocities of the logarithms of the horizontal
and vertical scale. For every such velocity the first variation vanishes. -/
theorem global_stress (H : Ground.L12) (s : Steep m n) {x : Shape}
    (hx : ∀ y, e m n x ≤ e m n y) (α β : ℝ) :
    HasSum (fun i => slopeV m n (‖point x i‖^2) *
      rate (2*α*a x^2) (2*β*b x^2) i) 0 := by
  obtain ⟨A,Q,h,rfl⟩ := low_enclosed H s ((hx 0).trans (ideal_upper s).le)
  have ht : BoxMin m n A Q := ⟨h,fun _ _ _ => hx _⟩
  simp_rw [actual h]
  exact stress_zero s ht _ _
end Mie.Hcp
