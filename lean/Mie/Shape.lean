import Mie.Slope
import Mie.Shells
import Mie.Field

noncomputable section
open scoped Classical
open Ground Finset Real Filter Topology
namespace Mie.Hcp

/-- Independent squared nearest-neighbour lengths A (horizontal) and Q
(inclined). The third squared length has a negative coefficient of A. -/
def shape (A Q : ℝ) : Shape := (log (√A), log (√((3*Q-A)/2)))
def nearBox (A Q : ℝ) : Prop :=
  0.9999 ≤ A ∧ A ≤ 1.0001 ∧ 0.9999 ≤ Q ∧ Q ≤ 1.0001
def third (A Q : ℝ) := 4*Q-4*A/3
def lensq (A Q : ℝ) (i : Index) :=
  (A * hor i + ((3*Q-A)/2) * ver i)/9
def firstSum (m n A Q : ℝ) := 6 * W m n A + 6 * W m n Q

variable {m n A Q : ℝ}
lemma shape_sq (h : nearBox A Q) :
    a (shape A Q)^2 = A ∧ b (shape A Q)^2 = (3*Q-A)/2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have ha : 0 < A := by linarith
  have hb : 0 < (3*Q-A)/2 := by linarith
  simp only [and_self,shape,a,b,exp_log (sqrt_pos.mpr ha),exp_log (sqrt_pos.mpr hb),sq_sqrt ha.le,sq_sqrt hb.le]

lemma third_range (h : nearBox A Q) : 2 ≤ third A Q ∧ third A Q ≤ 2.67 := by
  obtain ⟨_,_,_,_⟩ := h
  unfold third
  constructor <;> linarith

lemma first_lower (h : nearBox A Q) : 0.99 ≤ min (a (shape A Q)) (b (shape A Q)) := by
  have ht := shape_sq h
  obtain ⟨_,_,_,_⟩ := h
  exact le_min (by nlinarith [a_pos (shape A Q)]) (by nlinarith [b_pos (shape A Q)])

lemma point_mem (x : Shape) (i : Index) : point x i ∈ P x :=
  (point_range x).subset ⟨i,rfl⟩

lemma point_apart (h : nearBox A Q) (F : Finset Index) :
    Apart 0.99 (F.image (point (shape A Q))) := by
  intro y hy z hz hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  exact (first_lower h).trans (P_dist (point_mem _ i) (point_mem _ j) hn)

lemma actual (h : nearBox A Q) (i : Index) :
    ‖point (shape A Q) i‖^2 = lensq A Q i := by
  have ht := norm_sq (shape A Q) i
  rw [(shape_sq h).1,(shape_sq h).2] at ht
  unfold lensq
  linarith

lemma comparison (h : nearBox A Q) (i : Index) :
    0.999 * ‖point 0 i‖^2 ≤ lensq A Q i := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have ha : (0:ℝ) ≤ hor i := by exact_mod_cast hor_nn i
  have hb : (0:ℝ) ≤ ver i := by exact_mod_cast ver_nn i
  unfold lensq
  linarith only [ideal_sq i,
    mul_le_mul_of_nonneg_right (by linarith : 0.999 ≤ A) ha,
    mul_le_mul_of_nonneg_right (by linarith : 0.999 ≤ (3*Q-A)/2) hb]

lemma term_eq (m n : ℝ) (h : nearBox A Q) (i : Index) :
    term m n (shape A Q) i = W m n (lensq A Q i) := by
  rw [← actual h,W_eq m n (sq_nonneg _),sqrt_sq (norm_nonneg _)]; rfl

lemma shells (s : Steep m n) (h : nearBox A Q) :
    ∑ i ∈ inner, term m n (shape A Q) i =
      firstSum m n A Q + 6 * W m n (A+Q) + 2 * W m n (third A Q) := by
  have ht := shape_sq h
  have hv := third_range h
  obtain ⟨_,_,_,_⟩ := h
  rw [inner_sum s,shellSum,firstSum,W_eq m n (by linarith : 0 ≤ A),
    W_eq m n (by linarith : 0 ≤ Q),W_eq m n (by linarith : 0 ≤ A+Q),
    W_eq m n (by linarith : 0 ≤ third A Q)]
  simp only [atShell,ht.1,ht.2,third]
  push_cast
  ring_nf

lemma ideal_box : nearBox 1 1 := by norm_num [nearBox]

lemma tail_floor (s : Steep m n) (h : nearBox A Q) {T : Finset Index}
    (ht : ∀ i ∈ T, i ∉ inner) : -1e-20 ≤ ∑ i ∈ T, term m n (shape A Q) i := by
  let y := point (shape A Q)
  let F := T.image y
  have lo (q) (hq : q ∈ F) : 1.7 ≤ dist (0:E) q := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    rw [dist_zero_left]
    dsimp [y]
    nlinarith [actual h i,comparison h i,outside_ideal i (ht i hi),norm_nonneg (point (shape A Q) i)]
  have u := dyadic (by decide : 100 ≤ 200) (by norm_num) (by norm_num)
    (point_apart h T) lo
  have ht : (∑ q ∈ F, 2 / dist (0:E) q ^ 200) ≤ 1e-20 := by
    change (∑ q ∈ F, 2 / dist (0:E) q ^ 200) * 0.99^3 * 1.7^200 ≤ 251 * 1.7^3 at u
    linarith only [u]
  rw [show F = T.image (point (shape A Q)) from rfl,sum_image (point_inj _).injOn] at ht
  apply le_trans (neg_le_neg ht)
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro i hi
  rw [dist_zero_left,← neg_div]
  have h₁ := lo (y i) (mem_image_of_mem y hi)
  rw [dist_zero_left] at h₁
  exact far200 s (le_trans (by norm_num : (1:ℝ) ≤ 1.7) h₁)

lemma energy_floor (s : Steep m n) (h : nearBox A Q) :
    firstSum m n A Q - 1e-12 ≤ 2 * e m n (shape A Q) := by
  have hv {z : ℝ} (hz : 1.99 ≤ z) : -1e-14 ≤ W m n z := by
    have hr : 1.4 ≤ √z := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ z),sqrt_nonneg z]
    rw [W_eq m n (by linarith)]
    apply le_trans _ (far200 s (by linarith : 1 ≤ √z))
    rw [le_div_iff₀ (pow_pos (by linarith : 0 < √z) _)]
    linarith only [pow_le_pow_left₀ (by norm_num) hr 200]
  have h₁ := hv (show 1.99 ≤ A+Q by obtain ⟨_,_,_,_⟩ := h; linarith)
  have h₂ := hv (show 1.99 ≤ third A Q by linarith [(third_range h).1])
  apply ge_of_tendsto (series s _)
  filter_upwards [eventually_ge_atTop inner] with F hF
  rw [← sum_sdiff hF, shells s h]
  linarith only [h₁,h₂,tail_floor s h (T := F \ inner) (fun _ hi => (mem_sdiff.mp hi).2)]
end Mie.Hcp
