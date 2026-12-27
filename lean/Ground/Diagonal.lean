import Ground.Tables

noncomputable section
open scoped RealInnerProductSpace Classical
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1600000

structure Realizes (h : Bool) (v : I → E) : Prop where
  unit : ∀ i, ⟪v i,v i⟫ = 1
  edge : ∀ i j, D h i j = 9 → ⟪v i,v j⟫ = 1/2
  far : ∀ i j, 9 < D h i j → ⟪v i,v j⟫ ≤ 0.2062

namespace Realizes
variable {h : Bool} {v : I → E} (r : Realizes h v) {p a b c d i j : I}
include r

lemma nb (e : D h i j = 9) : Nbr (v i) (v j) := ⟨r.unit _,r.edge i j e⟩

lemma dual (e : D h i j = 18) :
    ∃ u w, D h u w = 18 ∧ (1+⟪v i,v j⟫)*(1+⟪v u,v w⟫)=1 := by
  obtain ⟨u,w,uw,iu,iw,ju,jw⟩ := complement h i j e
  refine ⟨u,w,uw,(common (r.unit i) (r.unit j) (r.unit u) (r.unit w) ?_ ?_
    (r.edge _ _ iu) (r.edge _ _ iw) (r.edge _ _ ju) (r.edge _ _ jw)).1⟩
  · linarith [r.far i j (by omega)]
  · linarith [r.far u w (by omega)]

lemma lower (e : D h i j = 18) : -1/5 ≤ ⟪v i,v j⟫ := by
  obtain ⟨u,w,uw,b⟩ := r.dual e
  have z : 0 ≤ 1+⟪v i,v j⟫ := by
    have g := real_inner_self_nonneg (x := v i + v j)
    rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm (v i) (v j),
      r.unit,r.unit] at g
    linarith
  have t : ⟪v u,v w⟫ ≤ 1/4 := by linarith [r.far u w (by omega)]
  nlinarith [mul_le_mul_of_nonneg_left t z]

lemma altRule (e : Alt h p a b c d) : Rule ⟪v b,v c⟫ ⟪v d,v a⟫ ⟪v a,v c⟫ := by
  obtain ⟨pa,pb,pc,pd,ab,cd,bc,da,ac,bd⟩ := e
  exact alternating (r.unit p) (r.nb pa) (r.nb pb) (r.nb pc) (r.nb pd)
    (r.edge _ _ ab) (r.edge _ _ cd) (r.far _ _ (by omega)) (r.lower bc)
    (r.far _ _ (by omega)) (r.far _ _ (by omega))

lemma adjRule (e : Adj h p a b c d) : Rule ⟪v c,v d⟫ ⟪v d,v a⟫ ⟪v b,v d⟫ := by
  obtain ⟨pa,pb,pc,pd,ab,bc,cd,da,ac,bd⟩ := e
  exact adjacent (r.unit p) (r.nb pa) (r.nb pb) (r.nb pc) (r.nb pd)
    (r.edge _ _ ab) (r.edge _ _ bc) (r.far _ _ (by omega))

lemma turn (e : D h i j = 18) :
    ∃ u w, D h u w = 18 ∧ ∃ z, Rule ⟪v i,v j⟫ ⟪v u,v w⟫ z := by
  rcases turns h i j e with ⟨p,a,d,t⟩|⟨p,a,b,t⟩|⟨p,a,b,t⟩
  · exact ⟨d,a,t.2.2.2.2.2.2.2.1,_,r.altRule t⟩
  · exact ⟨j,a,t.2.2.2.2.2.2.2.1,_,r.adjRule t⟩
  · rw [real_inner_comm]
    exact ⟨i,a,t.2.2.2.2.2.2.2.1,_,r.adjRule t⟩

omit r in
lemma contradiction {x y z w : ℝ} (g : Rule x y z)
    (hx : 0 < x) (bx : x ≤ 0.2062) (by' : y ≤ 0.2062)
    (lo : -1/5 ≤ y) (dual : (1+y)*(1+w)=1) (mw : w ≤ x) : False := by
  have e := g.1
  have hs : 0 < x+y := by
    by_contra! h
    have hy : y < 0 := by linarith
    nlinarith [mul_neg_of_pos_of_neg hx hy,sq_nonneg (x+y)]
  have f : x+y+x*y < 0 := by
    nlinarith [mul_pos hs (show 0 < 4-9*(x+y) by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left mw (show 0 ≤ 1+y by linarith)]

lemma nonpos (e : D h i j = 18) : ⟪v i,v j⟫ ≤ 0 := by
  by_contra! hpos
  let s := Finset.univ.filter (fun a : I × I => D h a.1 a.2 = 18)
  have mem (a b) : (a,b) ∈ s ↔ D h a b = 18 := by simp [s]
  have m := (mem i j).mpr e
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := Finset.exists_max_image s
    (fun a => ⟪v a.1,v a.2⟫) ⟨_,m⟩
  have ab := (mem _ _).mp hab
  obtain ⟨u,w,uw,z,t⟩ := r.turn ab
  obtain ⟨k,l,kl,d⟩ := r.dual uw
  exact contradiction t (lt_of_lt_of_le hpos (hmax _ m)) (r.far _ _ (by omega))
    (r.far _ _ (by omega)) (r.lower uw) d (hmax _ ((mem _ _).mpr kl))

lemma square (e : D h i j = 18) : ⟪v i,v j⟫ = 0 := by
  obtain ⟨u,w,uw,b⟩ := r.dual e
  have g := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+⟪v i,v j⟫ by linarith [r.lower e])
    (r.nonpos uw)
  exact le_antisymm (r.nonpos e) (by linarith)

lemma opp (pa : D h p a = 9) (pc : D h p c = 9) (ac : ⟪v a,v c⟫ = -1/2) :
    v c = v p - v a := by
  apply sub_eq_zero.mp
  apply self_zero
  simp only [inner_sub_left,inner_sub_right,real_inner_comm (v p) (v a),
    real_inner_comm (v p) (v c),real_inner_comm (v a) (v c),
    r.unit,r.edge _ _ pa,r.edge _ _ pc,ac]
  norm_num

lemma altSub (p a c b d : I) (e : Alt h p a b c d) : v c = v p - v a := by
  have g := r.altRule e
  obtain ⟨pa,_,pc,_,_,_,bc,da,_⟩ := e
  exact r.opp pa pc (g.2 (r.square bc) (r.square da))

lemma adjSub (p b d a c : I) (e : Adj h p a b c d) : v d = v p - v b := by
  have g := r.adjRule e
  obtain ⟨_,pb,_,pd,_,_,cd,da,_⟩ := e
  exact r.opp pb pd (g.2 (r.square cd) (r.square da))

end Realizes
end Ground.Star
