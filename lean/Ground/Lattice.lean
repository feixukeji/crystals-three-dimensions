import Ground.Near
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

open Finset
@[simp] lemma vec_zero : vec 0 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [vec]
lemma vec_add (i j k l m n : ℝ) :
    vec i j k + vec l m n = vec (i+l) (j+m) (k+n) := by
  ext a
  fin_cases a <;> simp [vec] <;> ring
lemma vec_sub (i j k l m n : ℝ) :
    vec i j k - vec l m n = vec (i-l) (j-m) (k-n) := by
  ext a
  fin_cases a <;> simp [vec] <;> ring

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

lemma site_add (n m : Idx) : site (n+m) = site n + site m := by simp [site,vec_add]
lemma site_sub (n m : Idx) : site (n-m) = site n - site m := by simp [site,vec_sub]
@[simp] lemma site_zero : site 0 = 0 := by simp [site]

def q (n : Idx) : ℤ :=
  n.1^2+n.2.1^2+n.2.2^2+n.1*n.2.1+n.1*n.2.2+n.2.1*n.2.2

lemma site_sq (n : Idx) : ‖site n‖^2 = q n := by simp [site,vec_sq,q]

lemma q_bound (n : Idx) :
    n.1^2+n.2.1^2+n.2.2^2 ≤ 2*q n := by
  unfold q
  nlinarith [sq_nonneg (n.1+n.2.1+n.2.2)]

lemma q_pos (n : Idx) (h : n ≠ 0) : 1 ≤ q n := by
  have b := q_bound n
  by_contra! hc
  have c : q n ≤ 0 := by omega
  apply h
  ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
    nlinarith [sq_nonneg n.1,sq_nonneg n.2.1,sq_nonneg n.2.2]

lemma site_inj : Function.Injective site := by
  intro n m he
  by_contra hn
  have k : (1:ℝ) ≤ q (n-m) := by exact_mod_cast q_pos _ (sub_ne_zero.mpr hn)
  rw [← site_sq,site_sub,he] at k
  norm_num at k

lemma Λ_pack : Packing Λ := by
  rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ hn
  apply (sq_le_sq₀ zero_le_one dist_nonneg).mp
  rw [one_pow,dist_eq_norm_sub,← site_sub,site_sq]
  exact_mod_cast q_pos _ (sub_ne_zero.mpr (fun e => hn (congrArg _ e)))

lemma Λ_sub {u v : E} (hu : u ∈ Λ) (hv : v ∈ Λ) : u-v ∈ Λ := by
  obtain ⟨n,rfl⟩ := hu
  obtain ⟨m,rfl⟩ := hv
  exact ⟨_,site_sub n m⟩

lemma zero_Λ : (0:E) ∈ Λ := ⟨_,site_zero⟩

lemma approx_site (v : E) : ∃ n, dist v (site n) < 1.26 := by
  obtain ⟨i,j,k,rfl⟩ := vec_surj v
  have bound (u : ℝ) : (u - ↑⌊u+1/2⌋)^2 ≤ 1/4 := by
    have l := Int.floor_le (u+1/2)
    have r := Int.lt_floor_add_one (u+1/2)
    nlinarith
  refine ⟨(⌊i+1/2⌋,⌊j+1/2⌋,⌊k+1/2⌋),?_⟩
  apply (sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1.26)).mp
  rw [dist_eq_norm_sub,site,vec_sub,vec_sq]
  dsimp
  let f := fun u : ℝ => u - ↑⌊u+1/2⌋
  linarith [bound i,bound j,bound k,sq_nonneg (f i-f j),sq_nonneg (f i-f k),
    sq_nonneg (f j-f k)]

def cube (n : ℕ) : Finset Idx :=
  let I := Icc (-(n:ℤ)) (n:ℤ)
  I ×ˢ I ×ˢ I
lemma mem_cube {n : ℕ} {m : Idx} : m ∈ cube n ↔
    (-(n:ℤ) ≤ m.1 ∧ m.1 ≤ n) ∧ (-(n:ℤ) ≤ m.2.1 ∧ m.2.1 ≤ n) ∧
    (-(n:ℤ) ≤ m.2.2 ∧ m.2.2 ≤ n) := by simp only [cube,mem_product,mem_Icc]

lemma in_cube (m : Idx) (h : q m ≤ 3) : m ∈ cube 2 := by
  have b := q_bound m
  rw [mem_cube]
  norm_num
  have f (t : ℤ) (ht : t^2 ≤ 6) : -2 ≤ t ∧ t ≤ 2 := by
    constructor <;> by_contra! g
    · nlinarith [show t ≤ -3 by omega]
    · nlinarith [show 3 ≤ t by omega]
  exact ⟨f _ (by nlinarith), f _ (by nlinarith), f _ (by nlinarith)⟩

def shell (k : ℤ) := (cube 2).filter (fun m => 1 ≤ q m ∧ q m ≤ k)

set_option maxRecDepth 8192 in
lemma card_shell : (shell 1).card = 12 ∧ (shell 3).card = 42 := by decide +kernel

end Ground
