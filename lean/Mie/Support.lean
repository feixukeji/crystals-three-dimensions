import Ground.ChartStar
import Ground.Moment
noncomputable section
open scoped RealInnerProductSpace
open Ground (E)
open Ground.Star Real
namespace Mie.Star
set_option maxHeartbeats 1000000

private lemma ordered {a b c R : ℝ} (ha : b ≤ a) (hb : c ≤ b) (ht : 0 ≤ a+b+c)
    (e : a^2+b^2+c^2 = R^2) (u : a+b < R) (w : a-c < R) : False := by
  have hp : 0 ≤ a-c := by linarith
  have lt := pow_lt_pow_left₀ w hp (by decide : 2 ≠ 0)
  by_cases h : 0 ≤ b+c
  · have h₁ := pow_lt_pow_left₀ u (by linarith) (by decide : 2 ≠ 0)
    have h₂ := mul_nonneg h (sub_nonneg.mpr hb)
    have h₃ := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ b)
    nlinarith
  · rcases le_total b 0 with k|k
    · have h₁ : -b ≤ a := by linarith
      have h₂ := mul_le_mul h₁ (neg_le_neg hb) (by linarith) (by linarith)
      nlinarith
    · have h₁ := mul_le_mul ha (by linarith : b ≤ -c) k (by linarith)
      nlinarith

private lemma upper_half {a b c R : ℝ} (ht : 0 ≤ a+b+c) (e : a^2+b^2+c^2 = R^2)
    (u : a+b < R) (v : a+c < R) (w : b+c < R) (d₁ : a-b < R) (d₂ : b-a < R)
    (d₃ : a-c < R) (d₄ : c-a < R) (d₅ : b-c < R) (d₆ : c-b < R) : False := by
  rcases le_total b a with f|f
  · rcases le_total c b with g|g
    · exact ordered f g ht e u d₃
    rcases le_total c a with h|h
    · exact ordered h g (by linarith) (by linarith) v d₁
    · exact ordered h f (by linarith) (by linarith) (by linarith) d₆
  · rcases le_total c a with g|g
    · exact ordered f g (by linarith) (by linarith) (by linarith) d₅
    rcases le_total c b with h|h
    · exact ordered h g (by linarith) (by linarith) w d₂
    · exact ordered h f (by linarith) (by linarith) (by linarith) d₄

lemma scaled_dot (x : E) (i j k : ℝ) :
    √2 * ⟪x,Ground.vec i j k⟫ = x 0*(j+k) + x 1*(i+k) + x 2*(i+j) := by
  rw [Ground.vec,real_inner_smul_right,mul_inv_cancel_left₀ (by positivity : √2 ≠ 0),dot]
  simp [Fin.sum_univ_succ]
  ring

lemma support (x : E) (h : Bool) : ∃ i : I, ‖x‖ ≤ √2 * ⟪x,std h i⟫ := by
  by_contra! he
  let a := x 0
  let b := x 1
  let c := -x 2
  let r := ‖x‖
  have e : a^2+b^2+c^2 = r^2 := by
    simp [r,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,a,b,c]
    ring
  have head : a-b < r ∧ b-a < r ∧ a-c < r ∧ c-a < r ∧ b-c < r ∧ c-b < r ∧
      a+b < r ∧ a+c < r ∧ b+c < r := by
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    have h₃ := he 3
    have h₄ := he 4
    have h₅ := he 5
    have h₆ := he 6
    have h₇ := he 7
    have h₈ := he 8
    unfold a b c r
    cases h <;> norm_num [std,Ground.site,fcc,scaled_dot] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ <;>
      repeat' first | constructor | linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  obtain ⟨p,q,u,v,w,y,i,j,k⟩ := head
  rcases le_total 0 (a+b+c) with l|l
  · exact upper_half l e i j k p q u v w y
  have ls := he 9
  have lt := he 10
  have lu := he 11
  cases h
  · norm_num [std,Ground.site,fcc,scaled_dot] at ls lt lu
    apply upper_half (a := -a) (b := -b) (c := -c) (R := r) <;>
      unfold a b c r at * <;> linarith only [l,e,p,q,u,v,w,y,ls,lt,lu]
  · norm_num [std,scaled_dot] at ls lt lu
    let t := 2*(a+b+c)/3
    have g : (a-t)^2+(b-t)^2+(c-t)^2 = r^2 := by rw [← e]; unfold t; ring
    apply upper_half (a := a-t) (b := b-t) (c := c-t) (R := r) _ g <;>
      unfold t a b c r at * <;> linarith only [l,p,q,u,v,w,y,ls,lt,lu]

lemma std_unit (h : Bool) (i : I) : ‖std h i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  cases h <;> fin_cases i <;> norm_num [std,Ground.site,fcc,vec_sq]
end Mie.Star
