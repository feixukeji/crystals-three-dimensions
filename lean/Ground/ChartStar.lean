import Ground.Diagonal

noncomputable section
open scoped RealInnerProductSpace Classical
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Finset
lemma vec_sq (i j k : ℝ) :
    ‖vec i j k‖^2 = i^2+j^2+k^2+i*j+i*k+j*k := by
  rw [vec, norm_smul, mul_pow, norm_inv,inv_pow,Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by norm_num),EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ]
  <;> ring

lemma vec_surj (v : E) : ∃ i j k, vec i j k = v := by
  let a := v 0 * Real.sqrt 2
  let b := v 1 * Real.sqrt 2
  let c := v 2 * Real.sqrt 2
  refine ⟨(b+c-a)/2,(a+c-b)/2,(a+b-c)/2,?_⟩
  have h : Real.sqrt 2 ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [vec,a,b,c] <;> field_simp <;> ring


def fcc : I → Idx := ![(1,0,0),(0,1,0),(-1,1,0),(-1,0,0),(0,-1,0),(1,-1,0),
  (0,0,1),(-1,0,1),(0,-1,1),(0,0,-1),(1,0,-1),(0,1,-1)]
def std (h : Bool) : I → E :=
  if h then ![vec 1 0 0,vec 0 1 0,vec (-1) 1 0,vec (-1) 0 0,vec 0 (-1) 0,vec 1 (-1) 0,
     vec 0 0 1,vec (-1) 0 1,vec 0 (-1) 1,
     vec (2/3) (2/3) (-1),vec (-1/3) (2/3) (-1),vec (2/3) (-1/3) (-1)]
  else site ∘ fcc

def q (n : Idx) : ℤ :=
  n.1^2+n.2.1^2+n.2.2^2+n.1*n.2.1+n.1*n.2.2+n.2.1*n.2.2
lemma site_sq (n : Idx) : ‖site n‖^2 = q n := by simp [site,vec_sq,q]

lemma codes : ∀ n ∈ Icc (-1:ℤ) 1 ×ˢ Icc (-1:ℤ) 1 ×ˢ Icc (-1:ℤ) 1,
    q n = 1 → ∃ i, fcc i = n := by decide +kernel

lemma FCC : FCCStar = Set.range (std false) := by
  ext x
  constructor
  · rintro ⟨⟨n,rfl⟩,u⟩
    have sq := site_sq n
    rw [u,one_pow] at sq
    have t : q n = 1 := by exact_mod_cast sq.symm
    have small (i : ℤ) (hi : i^2 ≤ 2) : i ∈ Icc (-1:ℤ) 1 := by
      rw [mem_Icc]
      constructor <;> by_contra! hc
      · nlinarith [show i ≤ -2 by omega]
      · nlinarith [show 2 ≤ i by omega]
    have b : n.1^2+n.2.1^2+n.2.2^2 ≤ 2 := by
      unfold q at t
      nlinarith [sq_nonneg (n.1+n.2.1+n.2.2)]
    obtain ⟨i,hi⟩ := codes n (by
      rw [mem_product,mem_product]
      refine ⟨small _ ?_, small _ ?_, small _ ?_⟩ <;> nlinarith [sq_nonneg n.1,
        sq_nonneg n.2.1,sq_nonneg n.2.2]) t
    exact ⟨i,congrArg site hi⟩
  · rintro ⟨i,rfl⟩
    refine ⟨⟨fcc i,rfl⟩,?_⟩
    change ‖site (fcc i)‖ = 1
    have t := site_sq (fcc i)
    rw [(by decide : ∀ i, q (fcc i) = 1) i,Int.cast_one] at t
    nlinarith [norm_nonneg (site (fcc i))]

lemma HCP : HCPStar = Set.range (std true) := by
  ext x
  simp [HCPStar,Set.mem_range,std,I,Fin.exists_fin_succ,eq_comm]
  simp only [or_assoc,or_left_comm,or_comm]

def coord (i j k : Fin 3) (x : E) := (x j + x k - x i) * Real.sqrt 2/2

def frame (a b c : E) : E →ₗ[ℝ] E where
  toFun x := coord 0 1 2 x • a + coord 1 0 2 x • b + coord 2 0 1 x • c
  map_add' x y := by
    simp only [coord,PiLp.add_apply]
    module
  map_smul' r x := by
    simp only [coord,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
    module

lemma frame_vec (a b c : E) (i j k : ℝ) :
    frame a b c (vec i j k) = i • a + j • b + k • c := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  have ea : coord 0 1 2 (vec i j k) = i := by simp [coord,vec]; field_simp; ring
  have eb : coord 1 0 2 (vec i j k) = j := by simp [coord,vec]; field_simp; ring
  have ec : coord 2 0 1 (vec i j k) = k := by simp [coord,vec]; field_simp; ring
  change coord _ _ _ _ • a + coord _ _ _ _ • b + coord _ _ _ _ • c = _
  rw [ea,eb,ec]

lemma makeFrame {a b c : E} (aa : ⟪a,a⟫ = 1) (bb : ⟪b,b⟫ = 1) (cc : ⟪c,c⟫ = 1)
    (ab : ⟪a,b⟫ = 1/2) (bc : ⟪b,c⟫ = 1/2) (ac : ⟪a,c⟫ = 1/2) :
    ∃ Q : Rotation, ∀ i j k, Q (vec i j k) = i • a + j • b + k • c := by
  have good (x : E) : ‖frame a b c x‖ = ‖x‖ := by
    obtain ⟨i,j,k,rfl⟩ := vec_surj x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [frame_vec,vec_sq,← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm a b,real_inner_comm a c,real_inner_comm b c,aa,bb,cc,ab,bc,ac]
    ring
  let f : E →ₗᵢ[ℝ] E := ⟨frame a b c,good⟩
  exact ⟨f.toLinearIsometryEquiv rfl,frame_vec a b c⟩
end Ground.Star
