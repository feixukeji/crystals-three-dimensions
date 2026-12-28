import Ground.Grid
/-! Sharpen the interpolation in Ground.Interpolate and Ground.Fixed,
leaving slack in the already checked integer bounds for every belt box. -/
noncomputable section
open Ground.Star Real
namespace Mie.Star
set_option maxHeartbeats 1600000

def fineFee (w : ℝ) := 0.000000004*w^2

lemma fine_arc {a b t l r L U : ℝ} (h : a^2 + b^2 ≤ 1) (hl : l ≤ t) (hr : t ≤ r)
    (g : ∀ x, x=l ∨ x=r → L ≤ a * C x + b * S x ∧ a * C x + b * S x ≤ U) :
    L - fineFee (r-l) ≤ a*C t+b*S t ∧ a*C t+b*S t ≤ U+fineFee (r-l) := by
  have f : (rad r-rad l)^2/8 ≤ fineFee (r-l) := by
    have m : π^2 ≤ 3.15^2 := by nlinarith [pi_lt_d2,pi_pos]
    rw [← rad_sub]
    unfold fineFee rad
    linarith [mul_le_mul_of_nonneg_right m (sq_nonneg (r-l)),sq_nonneg (r-l)]
  have l' := g _ (Or.inl rfl)
  have r' := g _ (Or.inr rfl)
  refine ⟨?_, (arc_upper h (rad_le.mpr hl) (rad_le.mpr hr) l'.2 r'.2).trans
    (add_le_add_right f _)⟩
  unfold C S at *
  have z := arc_upper (a := -a) (b := -b) (U := -L) (by nlinarith)
    (rad_le.mpr hl) (rad_le.mpr hr) (by linarith) (by linarith)
  linarith

lemma fine_sph {a b x y w h d L U : ℝ} (la : x ≤ a) (ra : a ≤ x+w)
    (lb : y ≤ b) (rb : b ≤ y+h)
    (g : ∀ i, i=x ∨ i=x+w → ∀ j, j=y ∨ j=y+h → L ≤ sph i j d ∧ sph i j d ≤ U) :
    L-fineFee w-fineFee h ≤ sph a b d ∧ sph a b d ≤ U+fineFee w+fineFee h := by
  have f (j) (hj : j=y ∨ j=y+h) :
      L-fineFee w ≤ C a*C j+S a*S j*C d ∧ C a*C j+S a*S j*C d ≤ U+fineFee w := by
    have m := fine_arc (L := L) (U := U) (coef j d) la ra (by
      intro i hi
      have t := g i hi j hj
      unfold sph at t
      constructor <;> linarith)
    rw [add_sub_cancel_left] at m
    constructor <;> linarith
  have m := fine_arc (L := L-fineFee w) (U := U+fineFee w) (coef a d) lb rb (by
    intro j hj; constructor <;> linarith [f j hj])
  rw [add_sub_cancel_left] at m
  unfold sph
  constructor <;> linarith

lemma reserve {a b : Box} {x y z w : ℝ} (ha : valid a) (hb : valid b)
    (u : Inside a x y) (v : Inside b z w) (ly : 0 ≤ y) (lw : 0 ≤ w)
    (uy : y ≤ 36000) (uw : w ≤ 36000)
    (hw : 100 ≤ a.w ∨ 100 ≤ b.w) :
    value (lower a b) + 0.0003 ≤ sph x z (y-w) ∧ sph x z (y-w) ≤ value (upper a b) - 0.0003 := by
  have margin : (100:ℝ)^2 ≤ (a.w:ℝ)^2 + (b.w:ℝ)^2 := by
    rcases hw with h|h
    · have : (100:ℝ) ≤ a.w := by exact_mod_cast h
      nlinarith [sq_nonneg (b.w:ℝ)]
    · have : (100:ℝ) ≤ b.w := by exact_mod_cast h
      nlinarith [sq_nonneg (a.w:ℝ)]
  have hl := (fine_sph (L := value (minimum a b)-0.0000002) (U := 1)
    (d := du a b) u.1 u.2.1 v.1 v.2.1
    (fun i hi j hj => ⟨corner_lo ha hb hi hj,(sph_range _ _ _).2⟩)).1
  have hr := (fine_sph (L := -1) (U := value (maximum a b)+0.0000002)
    (d := dl a b) u.1 u.2.1 v.1 v.2.1
    (fun i hi j hj => ⟨(sph_range _ _ _).1,corner_hi ha hb hi hj⟩)).2
  have f {q : Box} {x y} (hq : valid q) (o : Inside q x y) : 0 ≤ S x :=
    spos ((Nat.cast_nonneg _).trans o.1) (o.2.1.trans (by exact_mod_cast hq.1))
  have pos := mul_nonneg (f ha u) (f hb v)
  obtain ⟨m,n⟩ := circ_bounds ha.2 hb.2 u v ly lw uy uw
  have mx : (du a b:ℝ) ≤ 18000 := by exact_mod_cast (show du a b ≤ 18000 from min_le_left _ _)
  have mn : (0:ℝ) ≤ dl a b := Nat.cast_nonneg _
  have g {r s : ℝ} (a : 0 ≤ r) (b : s ≤ 18000) (c : r ≤ s) :
      sph x z s ≤ sph x z r := by
    have t : C s ≤ C r := cos_le_cos_of_nonneg_of_le_pi (by simpa using rad_le.mpr a)
      (by simpa using rad_le.mpr b) (rad_le.mpr c)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left t pos)
  rw [show sph x z (y-w) = sph x z (circ (y-w)) by rw [sph,sph,cosine_arc]]
  refine ⟨le_trans ?_ (g (mn.trans m) mx n),le_trans (g mn (n.trans mx) m) ?_⟩
  · unfold lower value error
    push_cast
    unfold fineFee value at hl
    linarith
  · unfold upper value error
    push_cast
    unfold fineFee value at hr
    linarith
end Mie.Star
