import Ground.Moment
noncomputable section
open scoped RealInnerProductSpace Classical
open Real
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1500000

def rad (x : ℝ) := x * π / 18000
def C (x : ℝ) := cos (rad x)
def S (x : ℝ) := sin (rad x)

lemma rad_sub (x y) : rad (x-y) = rad x - rad y := by unfold rad; ring
lemma rad_add (x y) : rad (x+y) = rad x + rad y := by unfold rad; ring
lemma rad_le {x y} : rad x ≤ rad y ↔ x ≤ y := by
  unfold rad; rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<18000),mul_le_mul_iff_left₀ pi_pos]
lemma rad_lt {x y} : rad x < rad y ↔ x < y := lt_iff_lt_of_le_iff_le rad_le
@[simp] lemma rad_zero : rad 0 = 0 := by simp [rad]
@[simp] lemma rad_half : rad 18000 = π := by unfold rad; ring
@[simp] lemma rad_full : rad 36000 = 2*π := by unfold rad; ring
lemma c_turn (x : ℝ) : C (36000-x) = C x := by rw [C,C,rad_sub,rad_full,cos_two_pi_sub]
lemma c_neg (x : ℝ) : C (-x) = C x := by simp [C,rad,neg_div]
lemma c_shift (x : ℝ) : C (x+36000) = C x := by rw [C,C,rad_add,rad_full,cos_add_two_pi]
lemma c_shift' (x : ℝ) : C (x-36000) = C x := by rw [C,C,rad_sub,rad_full,cos_sub_two_pi]
lemma c_cos {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 18000) (e : x < y) : C y < C x := by
  apply cos_lt_cos_of_nonneg_of_le_pi _ _ (rad_lt.mpr e)
  · simpa using rad_le.mpr hx
  · simpa using rad_le.mpr hy

-- Integer approximant on the first quadrant. Argument n is in thousandths
-- of a grid unit. Double the angle after applying Taylor on [0, pi/4].
def den : ℤ := 36000000 * 1000000000000
def arg (n : ℤ) := n * 3141592653589
def numer (r : ℤ) : ℤ :=
  479001600 * den^12 - 239500800 * r^2 * den^10 + 19958400 * r^4 * den^8
  - 665280 * r^6 * den^6 + 11880 * r^8 * den^4 - 132 * r^10 * den^2 + r^12
def denom := 479001600 * den^12
def approx (n : ℤ) := ((2 * (numer (arg n))^2 - denom^2) * 100000000) / denom^2

lemma approx_bound (n : ℤ) (l : 0 ≤ n) (h : n ≤ 9000000) :
    |C (n/1000) - (approx n : ℝ)/100000000| ≤ 0.00000002 := by
  let x : ℝ := (arg n:ℝ)/den
  have l' : (0:ℝ) ≤ n := by exact_mod_cast l
  have h' : (n:ℝ) ≤ 9000000 := by exact_mod_cast h
  have ax : |x| ≤ 1 := by
    rw [abs_le]
    norm_num [x,arg,den]
    constructor <;> linarith
  have cx : |C (n/1000) - cos (2*x)| ≤ 0.000000001 := by
    apply (abs_cos_sub_cos_le _ _).trans
    rw [abs_le]
    norm_num [rad,x,arg,den]
    constructor <;> linarith [mul_le_mul_of_nonneg_left pi_gt_d20.le l',
      mul_le_mul_of_nonneg_left pi_lt_d20.le l']
  let a : ℝ := (numer (arg n):ℝ)/denom
  have err : |cos x - a| ≤ 1/87178291200 := by
    have m := Real.abs_cos_sub_sum_range_le ax 7
    have e : ∑ i ∈ Finset.range 7, (-1:ℝ)^i*x^(2*i)/↑(2*i).factorial = a := by
      norm_num [Finset.sum_range_succ,Nat.factorial,x,a,numer,denom,den]
      <;> ring
    rw [e] at m
    apply m.trans
    norm_num [Nat.factorial]
    <;> nlinarith [pow_le_pow_left₀ (abs_nonneg x) ax 14]
  have close : |cos (2*x) - (2*a^2-1)| ≤ 0.000000001 := by
    rw [cos_two_mul,show 2*cos x^2-1-(2*a^2-1)=2*(cos x-a)*(cos x+a) by ring,
      abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have u : |cos x + a| ≤ 3 := by
      rw [abs_le] at *
      constructor <;> linarith [neg_one_le_cos x,cos_le_one x]
    nlinarith [mul_le_mul err u (abs_nonneg _) (by norm_num)]
  have rnd : |2*a^2-1 - (approx n:ℝ)/100000000| ≤ 0.00000001 := by
    let r := (2*(numer (arg n))^2 - denom^2)*100000000
    have hd : 0 < denom^2 := by decide
    have t := Int.emod_add_mul_ediv r (denom^2)
    have t1 : denom^2*approx n ≤ r := by
      change denom^2*(r / denom^2) ≤ _
      linarith [Int.emod_nonneg r hd.ne']
    have t2 : r ≤ denom^2*approx n + denom^2 := by
      change r ≤ denom^2*(r / denom^2)+_
      linarith [Int.emod_lt_of_pos r hd]
    have d1 : (denom:ℝ)^2*approx n ≤ (2*(numer (arg n):ℝ)^2-(denom:ℝ)^2)*100000000 :=
      by exact_mod_cast t1
    have d2 : (2*(numer (arg n):ℝ)^2-(denom:ℝ)^2)*100000000 ≤
        (denom:ℝ)^2*approx n+(denom:ℝ)^2 := by exact_mod_cast t2
    have hd' : (0:ℝ)<denom := by exact_mod_cast (show 0 < denom by decide)
    rw [abs_le]
    unfold a
    constructor <;> field_simp <;> linarith
  rw [abs_le] at cx close rnd ⊢
  constructor <;> linarith

lemma c_low : 1/3 < C 7052.87 := by
  have e := approx_bound 7052870 (by decide) (by decide)
  rw [show approx 7052870 = 33333463 by decide +kernel,abs_le] at e
  norm_num at e
  rw [show (7052.87:ℝ)=7052870/1000 by norm_num]
  linarith

lemma c_high : C 7052.88 < 1/3 := by
  have e := approx_bound 7052880 (by decide) (by decide)
  rw [show approx 7052880 = 33333299 by decide +kernel,abs_le] at e
  norm_num at e
  rw [show (7052.88:ℝ)=7052880/1000 by norm_num]
  linarith

lemma c_wide : (4*0.2062-1)/3 < C 9334 := by
  have e := approx_bound 8666000 (by decide) (by decide)
  rw [show approx 8666000 = 5826098 by decide +kernel,abs_le] at e
  norm_num at e
  rw [C,show rad 9334 = π-rad 8666 by unfold rad; ring,cos_pi_sub]
  change _ < -C 8666
  linarith

lemma c_far : 0.2062 < C 7800 := by
  have e := approx_bound 7800000 (by decide) (by decide)
  rw [show approx 7800000 = 20791169 by decide +kernel,abs_le] at e
  norm_num at e
  linarith

lemma sector {x : ℝ} (l : 0 ≤ x) (h : x ≤ 18000)
    (e : C x = 1/3 ∨ C x ≤ (4*0.2062-1)/3) :
    7052.87 ≤ x ∧ x ≤ 7052.88 ∨ 9334 ≤ x := by
  rcases e with e|e
  · left
    constructor <;> by_contra! g
    · linarith [c_cos l (show (7052.87:ℝ) ≤ 18000 by norm_num) g,c_low]
    · linarith [c_cos (by norm_num) h g,c_high]
  · right
    by_contra! g
    linarith [c_cos l (by norm_num) g,c_wide]
end Ground.Star
