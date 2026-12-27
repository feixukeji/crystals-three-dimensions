import Ground.Statement

noncomputable section
open scoped RealInnerProductSpace
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1800000

variable {p q a b c d : E}
theorem plane (hp : ⟪p,p⟫ ≠ 0) (ha : ⟪p,a⟫ = 0) (hb : ⟪p,b⟫ = 0)
    (hc : ⟪p,c⟫ = 0) :
    ⟪a,a⟫ * ⟪b,b⟫ * ⟪c,c⟫ + 2 * ⟪a,b⟫ * ⟪b,c⟫ * ⟪a,c⟫ =
    ⟪a,a⟫ * ⟪b,c⟫^2 + ⟪b,b⟫ * ⟪a,c⟫^2 + ⟪c,c⟫ * ⟪a,b⟫^2 := by
  have det : (Matrix.gram ℝ ![p,a,b,c]).det = 0 := by
    by_contra h
    have := (Matrix.linearIndependent_of_det_gram_ne_zero h).fintype_card_le_finrank
    simp [E] at this
  rw [Matrix.det_succ_row_zero] at det
  simp [Fin.sum_univ_succ,Matrix.gram_apply,ha,hb,hc] at det
  have z := det.resolve_left (fun h => hp (by simp [h]))
  rw [Matrix.det_fin_three] at z
  simp [Matrix.gram_apply,real_inner_comm a b,real_inner_comm b c,real_inner_comm a c] at z
  simp only [real_inner_self_eq_norm_sq]
  linarith

theorem line (hp : ⟪p,p⟫ ≠ 0) (hq : ⟪q,q⟫ ≠ 0) (hpq : ⟪p,q⟫ = 0)
    (ha : ⟪p,a⟫ = 0) (hb : ⟪p,b⟫ = 0) (hqa : ⟪q,a⟫ = 0) (hqb : ⟪q,b⟫ = 0) :
    ⟪a,a⟫ * ⟪b,b⟫ = ⟪a,b⟫^2 := by
  apply mul_left_cancel₀ hq
  have e := plane hp hpq ha hb
  rw [hqa,hqb] at e
  linarith

lemma self_zero (h : ⟪a,a⟫ = 0) : a = 0 := by simpa [real_inner_self_eq_norm_sq] using h

lemma common (aa : ⟪a,a⟫ = 1) (bb : ⟪b,b⟫ = 1)
    (cc : ⟪c,c⟫ = 1) (dd : ⟪d,d⟫ = 1)
    (ab : ⟪a,b⟫ < 1) (cd : ⟪c,d⟫ < 1)
    (ac : ⟪a,c⟫ = 1/2) (ad : ⟪a,d⟫ = 1/2)
    (bc : ⟪b,c⟫ = 1/2) (bd : ⟪b,d⟫ = 1/2) :
    (1+⟪a,b⟫)*(1+⟪c,d⟫) = 1 ∧ (1+⟪a,b⟫) • (c+d) = a+b := by
  have l : ⟪a+b,a+b⟫ * ⟪c+d,c+d⟫ = ⟪a+b,c+d⟫^2 := by
    apply line (p := a-b) (q := c-d) <;>
      simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
        real_inner_comm a b,real_inner_comm c d,real_inner_comm a c,real_inner_comm a d,
        real_inner_comm b c,real_inner_comm b d,aa,bb,cc,dd,ac,ad,bc,bd] <;> linarith
  simp only [inner_add_left,inner_add_right,real_inner_comm a b,real_inner_comm c d,
    aa,bb,cc,dd,ac,ad,bc,bd] at l
  have h : (1+⟪a,b⟫)*(1+⟪c,d⟫) = 1 := by linarith
  refine ⟨h,sub_eq_zero.mp (self_zero ?_)⟩
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,
    real_inner_comm a b,real_inner_comm c d,real_inner_comm a c,real_inner_comm a d,
    real_inner_comm b c,real_inner_comm b d,aa,bb,cc,dd,ac,ad,bc,bd]
  linear_combination 2*(1+⟪a,b⟫)*h

def tanV (p a : E) := (2:ℝ) • a - p
structure Nbr (p a : E) : Prop where
  unit : ⟪a,a⟫ = 1
  edge : ⟪p,a⟫ = 1/2

variable (pp : ⟪p,p⟫ = 1)
include pp
lemma td (na : Nbr p a) (nb : Nbr p b) :
    ⟪tanV p a,tanV p b⟫ = 4*⟪a,b⟫-1 := by
  simp only [tanV,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm p a,na.edge,nb.edge,pp]
  norm_num
  <;> ring

lemma ts (na : Nbr p a) : ⟪tanV p a,tanV p a⟫ = 3 := by rw [td pp na na,na.unit]; norm_num
lemma tp (na : Nbr p a) : ⟪p,tanV p a⟫ = 0 := by
  simp only [tanV,inner_sub_right,real_inner_smul_right,na.edge,pp]
  norm_num

def poly (t z : ℝ) := 3*t^2-2*t*z+3*z^2
lemma three (na : Nbr p a) (nb : Nbr p b) (nc : Nbr p c)
    (ab : ⟪a,b⟫ = 1/2) : poly (4*⟪b,c⟫-1) (4*⟪a,c⟫-1) = 24 := by
  have h := plane (show ⟪p,p⟫ ≠ 0 by linarith) (tp pp na) (tp pp nb) (tp pp nc)
  rw [ts pp na,ts pp nb,ts pp nc,td pp na nb,td pp nb nc,td pp na nc,ab] at h
  unfold poly
  linarith

omit pp in
lemma unique_neg {t z w : ℝ} (h : -1.8 ≤ t) (ht : t ≤ 0)
    (hz : z < 0) (hw : w < 0) (a : poly t z = 24) (b : poly t w = 24) : z = w := by
  unfold poly at *
  have l : (z-w)*(3*z+3*w-2*t) = 0 := by linarith
  rcases mul_eq_zero.mp l with e|e
  · linarith
  · have g : 3*t^2-3*z*w=24 := by linear_combination a - z*e
    nlinarith

lemma cross (na : Nbr p a) (nb : Nbr p b) (nc : Nbr p c) (nd : Nbr p d)
    (ab : ⟪a,b⟫ = 1/2) (cd : ⟪c,d⟫ = 1/2) (bc : ⟪b,c⟫ ≤ 0.2062)
    (eq : ⟪a,c⟫ = ⟪b,d⟫) :
    (3+(4*⟪b,c⟫-1))*(3+(4*⟪d,a⟫-1)) = (1+(4*⟪a,c⟫-1))^2 := by
  have g : ⟪tanV p b + tanV p c,tanV p b + tanV p c⟫ *
      ⟪tanV p a + tanV p d,tanV p a + tanV p d⟫ =
      ⟪tanV p b + tanV p c,tanV p a + tanV p d⟫ ^ 2 := by
    apply line (p := p) (q := tanV p b - tanV p c) (by linarith) <;>
      simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
        tp pp nb,tp pp nc,tp pp na,tp pp nd,ts pp nb,ts pp nc,td pp nb nc,
        td pp nc nb,td pp nb na,td pp nc na,td pp nb nd,td pp nc nd,
        real_inner_comm b c,real_inner_comm a b,real_inner_comm a c,ab,cd,eq] <;> linarith
  simp only [inner_add_left,inner_add_right,ts pp nb,ts pp nc,ts pp na,ts pp nd,
    td pp nb nc,td pp nc nb,td pp na nd,td pp nd na,td pp nb na,td pp nc na,td pp nb nd,
    td pp nc nd,real_inner_comm b c,real_inner_comm a b,real_inner_comm a c,real_inner_comm d a,
    ab,cd,eq] at g
  rw [eq]
  linarith

omit pp in
lemma alt_calc {x y z : ℝ} (lo : -1/5 ≤ x)
    (q : poly (4*x-1) z = 24)
    (c : (3+(4*x-1))*(3+(4*y-1)) = (1+z)^2) :
    3*((4*x-1)+(4*y-1))=2*z := by
  apply mul_left_cancel₀ (show 3+(4*x-1) ≠ 0 by linarith)
  unfold poly at q
  linarith

def Rule (x y z : ℝ) : Prop :=
  4*x*y=9*(x+y)^2-8*(x+y) ∧ (x=0 → y=0 → z = -1/2)

omit pp in
lemma rule_calc {x y z : ℝ} (q : poly (4*x-1) (4*z-1) = 24)
    (e : 3*((4*x-1)+(4*y-1))=2*(4*z-1)) : Rule x y z := by
  constructor
  · have u : 4*z-1=6*(x+y)-3 := by linarith
    rw [u] at q
    unfold poly at q
    linarith
  · intro hx hy
    linarith

lemma alternating (na : Nbr p a) (nb : Nbr p b) (nc : Nbr p c) (nd : Nbr p d)
    (ab : ⟪a,b⟫ = 1/2) (cd : ⟪c,d⟫ = 1/2)
    (bc : ⟪b,c⟫ ≤ 0.2062) (lo : -1/5 ≤ ⟪b,c⟫)
    (ac : ⟪a,c⟫ ≤ 0.2062) (bd : ⟪b,d⟫ ≤ 0.2062) :
    Rule ⟪b,c⟫ ⟪d,a⟫ ⟪a,c⟫ := by
  have q := three pp na nb nc ab
  have r := three pp nd nc nb ((real_inner_comm c d).trans cd)
  rw [real_inner_comm b c,real_inner_comm b d] at r
  have eq : ⟪a,c⟫ = ⟪b,d⟫ := by
    linarith [unique_neg (by linarith) (by linarith) (by linarith) (by linarith) q r]
  exact rule_calc q (alt_calc lo q (cross pp na nb nc nd ab cd bc eq))

lemma adjacent (na : Nbr p a) (nb : Nbr p b) (nc : Nbr p c) (nd : Nbr p d)
    (ab : ⟪a,b⟫ = 1/2) (bc : ⟪b,c⟫ = 1/2) (ac : ⟪a,c⟫ ≤ 0.2062) :
    Rule ⟪c,d⟫ ⟪d,a⟫ ⟪b,d⟫ := by
  have g := (common pp nb.unit na.unit nc.unit (by linarith [nb.edge])
    (by linarith) na.edge nc.edge ((real_inner_comm a b).trans ab) bc).2
  have h := congrArg (fun v => ⟪v,d⟫) g
  simp only [real_inner_smul_left,inner_add_left,nd.edge,nb.edge,real_inner_comm d a] at h
  exact rule_calc (three pp nb nc nd bc) (by linarith)
end Ground.Star
