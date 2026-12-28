import Mie.Fan

/-! Among the four common neighbours of a short bond, the two
neighbours of a fixed vertex in circular order are exactly the
ones at distance at most 1.55. This test works from either endpoint. -/
noncomputable section
open scoped Classical RealInnerProductSpace
open Ground (E)
open Ground.Star Finset Real
namespace Mie.Star.Fan
set_option maxHeartbeats 1000000
variable {F : Finset E} {p : E} (f : Fan F p) {i j k : I} {x y : E → ℝ}

lemma close_dot (d : dist (f.v i) (f.v j) ≤ 1.55) : -0.21 ≤ ⟪f.dir i,f.dir j⟫ := by
  have hi := abs_le.mp (f.radius i)
  have hj := abs_le.mp (f.radius j)
  have e := projected (f.pos i) (f.pos j)
  change 2 * (1-⟪f.dir i,f.dir j⟫) * _ = _ at e
  have b := mul_le_mul (by linarith : 0.999999 ≤ dist p (f.v i))
    (by linarith : 0.999999 ≤ dist p (f.v j)) (by norm_num) dist_nonneg
  apply le_of_mul_le_mul_right _ (mul_pos (f.pos i) (f.pos j))
  linarith only [e,b,sq_nonneg (dist p (f.v i)-dist p (f.v j)),
    pow_le_pow_left₀ dist_nonneg d 2]

lemma link (h : D f.h k i = 9) : f.dir i ∈ adj f.dirs (f.dir k) :=
  mem_filter.mpr ⟨f.dmem _,f.dshort h⟩

private lemma arc_small {t : ℝ} (hc : -0.7 < C t) :
    t < 13500 ∨ 22500 < t := by
  have h : C 13500 ≤ -0.7 := by
    rw [C,show rad 13500 = π-π/4 by unfold rad; ring,cos_pi_sub,cos_pi_div_four]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  have a (u : ℝ) (m : 13500 ≤ u) (n : u ≤ 18000) : C u ≤ C 13500 :=
    cos_le_cos_of_nonneg_of_le_pi (by simpa using rad_le.mpr (by norm_num : (0:ℝ) ≤ 13500))
      (by simpa using rad_le.mpr n) (rad_le.mpr m)
  by_contra! e
  rcases le_total t 18000 with h'|h'
  · linarith [a _ e.1 h']
  · have u := a (36000-t) (by linarith) (by linarith)
    rw [c_turn] at u
    linarith

def side (t : ℝ) : Prop := (7052.80 ≤ t ∧ t < 13500) ∨ (22500 < t ∧ t ≤ 28947.2)

lemma small_arc (s : Polar f.dirs (f.dir k) x y) (hk : D f.h k i = 9)
    (hl : D f.h k j = 9) (h₀ : y (f.dir i) = 0) (ne : i ≠ j)
    (d : dist (f.v i) (f.v j) ≤ 1.55) : side (y (f.dir j)) := by
  have u := f.link hk
  have v := f.link hl
  have l := s.west _ (f.dmem j)
  have g := pair_sector s f.gap u v (f.dir_injective.ne ne) (h₀.le.trans l)
  rw [h₀,sub_zero] at g
  obtain ⟨a,b,c,_,l₁,_⟩ := latitude s u
  obtain ⟨a',b',c',_,l₂,_⟩ := latitude s v
  have e := s.dot _ (f.dmem i) _ (f.dmem j)
  rw [sph,h₀,zero_sub,c_neg] at e
  have hc : -0.7 < C (y (f.dir j)) := by
    by_contra! h
    have m := mul_le_mul_of_nonneg_left h (mul_nonneg
      (by linarith : 0 ≤ S (x (f.dir i))) (by linarith : 0 ≤ S (x (f.dir j))))
    have n := mul_le_mul c c' (by norm_num) (by linarith)
    have o := mul_le_mul (neg_le_neg a) (neg_le_neg a') (by linarith) (by norm_num)
    linarith only [m,n,o,e,f.close_dot d]
  exact (arc_small hc).imp (fun h => ⟨g.1.min,h⟩)
    (fun h => ⟨h,by linarith [g.2.min]⟩)

lemma sep_az (s : Polar f.dirs (f.dir k) x y) (hi : D f.h k i = 9)
    (hj : D f.h k j = 9) (ne : i ≠ j) :
    7052.80 ≤ y (f.dir i)-y (f.dir j) ∨ 7052.80 ≤ y (f.dir j)-y (f.dir i) := by
  rcases le_total (y (f.dir i)) (y (f.dir j)) with he|he
  · exact .inr (pair_sector s f.gap (f.link hi) (f.link hj) (f.dir_injective.ne ne) he).1.min
  · exact .inl (pair_sector s f.gap (f.link hj) (f.link hi) (f.dir_injective.ne ne.symm) he).1.min

private lemma no_three {a b c : ℝ} (ha : side a) (hb : side b) (hc : side c)
    (u : 7052.80 ≤ a-b ∨ 7052.80 ≤ b-a) (v : 7052.80 ≤ a-c ∨ 7052.80 ≤ c-a)
    (w : 7052.80 ≤ b-c ∨ 7052.80 ≤ c-b) : False := by
  have far (a b : ℝ) (d : 7052.80 ≤ a-b ∨ 7052.80 ≤ b-a) :
      (7052.80 ≤ a ∧ a < 13500 → ¬ (7052.80 ≤ b ∧ b < 13500)) ∧
      (22500 < a ∧ a ≤ 28947.2 → ¬ (22500 < b ∧ b ≤ 28947.2)) := by
    constructor <;> intro m n <;> rcases d with h|h <;> linarith
  have f := far _ _ u
  have g := far _ _ v
  have h := far _ _ w
  rcases ha with l|r
  · exact h.2 (hb.resolve_left (f.1 l)) (hc.resolve_left (g.1 l))
  · exact h.1 (hb.resolve_right (f.2 r)) (hc.resolve_right (g.2 r))

lemma recognize (ki : D f.h k i = 9) (kj : D f.h k j = 9)
    (hd : Diag (f.v i) (f.v j)) : D f.h i j = 18 := by
  obtain ⟨a,b,ab,ka,kb,ia,ib⟩ := next_two _ _ _ ki
  have hne : i ≠ j := fun e => by have t := hd.1; rw [e,dist_self] at t; norm_num at t
  have long : D f.h i j ≠ 9 := fun h => by linarith [hd.1,(f.bond.mpr h).2]
  by_contra h
  have h' (c) (ic : D f.h i c = 9 ∨ D f.h i c = 18) :
      i ≠ c ∧ c ≠ j ∧ dist (f.v i) (f.v c) ≤ 1.55 := by
    refine ⟨by rintro rfl; rw [diag_zero] at ic; omega, by rintro rfl; omega, ?_⟩
    rcases ic with ic|ic
    · linarith [(f.bond.mpr ic).2]
    · exact (f.diagonal ic).2
  obtain ⟨x,y,s⟩ := polarize f.un (f.dmem k)
  have st := s.turn (f.dmem i) false
  have z : turn y (f.dir i) false (f.dir i) = 0 := by simp [turn,modTurn]
  obtain ⟨na,aj,da⟩ := h' a ia
  obtain ⟨nb,bj,db⟩ := h' b ib
  exact no_three (f.small_arc st ki ka z na da) (f.small_arc st ki kb z nb db)
    (f.small_arc st ki kj z hne hd.2) (f.sep_az st ka kb ab)
    (f.sep_az st ka kj aj) (f.sep_az st kb kj bj)

end Mie.Star.Fan
