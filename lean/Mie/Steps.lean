import Mie.Relabel
import Mie.HCP

noncomputable section
open scoped RealInnerProductSpace
open Ground (E Rotation)
open Ground.Star
namespace Mie.Star
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def step (x : Shape) : I → E :=
  ![u x,v x,v x-u x,-u x,-v x,u x-v x,
    d x,d x-u x,d x-v x,d x-w x,d x-w x-u x,d x-w x-v x]

def changeSide (i : I) (y : E) := if i < 6 then y else -y

def switchFrame (i : I) (Q : Rotation) : Rotation :=
  if i < 6 then Q else Q.trans (LinearIsometryEquiv.neg ℝ)

lemma switch_apply (i : I) (Q : Rotation) (y : E) :
    switchFrame i Q y = Q (changeSide i y) := by
  unfold switchFrame changeSide
  split
  · rfl
  · rw [map_neg]; rfl

lemma switch_dist (i : I) (Q T : Rotation) (y : E) :
    dist (switchFrame i Q y) (switchFrame i T y) = dist (Q y) (T y) := by
  simp only [switch_apply,changeSide]
  split <;> simp

lemma step_join (x : Shape) (i : I) :
    changeSide i (step x (back i)) = -step x i ∧
    changeSide i (step x (leftNew i)) = step x (leftStep i)-step x i ∧
    changeSide i (step x (rightNew i)) = step x (rightStep i)-step x i := by
  fin_cases i <;>
    norm_num [step,changeSide,back,leftNew,rightNew,leftStep,rightStep,Fin.reduceLT] <;>
    abel

lemma step_coset (x : Shape) (i : I) :
    (if i < 6 then step x i else step x i - d x) ∈ Mie.lat x := by
  have hu : u x ∈ Mie.lat x := ⟨1,0,0,by simp⟩
  have hv : v x ∈ Mie.lat x := ⟨0,1,0,by simp⟩
  have hw : w x ∈ Mie.lat x := ⟨0,0,1,by simp⟩
  have eu : d x-w x-u x-d x = -w x-u x := by abel
  have ev : d x-w x-v x-d x = -w x-v x := by abel
  fin_cases i <;> norm_num [step,Fin.reduceLT,eu,ev,hu,hv,hw,
    (Mie.lat x).sub_mem hu hv,(Mie.lat x).sub_mem hv hu,
    (Mie.lat x).sub_mem ((Mie.lat x).neg_mem hw) hu,
    (Mie.lat x).sub_mem ((Mie.lat x).neg_mem hw) hv]

lemma change_origin (x : Shape) (i : I) (z : E) :
    step x i + changeSide i z ∈ P x ↔ z ∈ P x := by
  have h := step_coset x i
  unfold changeSide
  split
  · next hi =>
    rw [ite_eq_left hi] at h
    rw [add_comm,P_shift x _ h]
  · next hi =>
    rw [ite_eq_right hi] at h
    rw [show step x i + -z = d x-z + (step x i-d x) by abel,P_shift x _ h,P_mem,P_mem]
    rw [show d x-z = -(z-d x) by abel,show -(z-d x)-d x = -z by abel,
      neg_mem_iff,neg_mem_iff,or_comm]

/-- Align the orthogonal coordinates of the crystal with the coordinates
used in the contact graph certificate. -/
lemma canonical : ∃ U : Rotation, ∀ i, U (std true i) = step 0 i := by
  have h : ⟪u 0,u 0⟫ = 1 ∧ ⟪v 0,v 0⟫ = 1 ∧ ⟪d 0,d 0⟫ = 1 ∧
      ⟪u 0,v 0⟫ = 1/2 ∧ ⟪v 0,d 0⟫ = 1/2 ∧ ⟪u 0,d 0⟫ = 1/2 := by
    rw [dot,dot,dot,dot,dot,dot]
    norm_num [d,u,v,w,a,b,Mie.h,Fin.sum_univ_succ]
    ring_nf
    simp only [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  obtain ⟨aa,bb,cc,ab,bc,ac⟩ := h
  obtain ⟨U,hU⟩ := makeFrame aa bb cc ab bc ac
  refine ⟨U,fun i => ?_⟩
  fin_cases i <;> simp [step,std,hU,d] <;> module

def stretchMap (x : Shape) : E →ₗ[ℝ] E where
  toFun y := !₂[a x*y 0, a x*y 1, b x*y 2]
  map_add' y z := by ext j; fin_cases j <;> simp [mul_add]
  map_smul' r y := by ext j; fin_cases j <;> simp <;> ring

lemma stretch_step (x : Shape) (i : I) : stretchMap x (step 0 i) = step x i := by
  have hu : stretchMap x (u 0) = u x := by ext j; fin_cases j <;> simp [stretchMap,u,a]
  have hv : stretchMap x (v 0) = v x := by
    ext j; fin_cases j <;> simp [stretchMap,v,a] <;> ring
  have hw : stretchMap x (w 0) = w x := by
    ext j; fin_cases j <;> simp [stretchMap,w,b]; ring
  fin_cases i <;> simp [step,d,hu,hv,hw]

def SmallShape (x : Shape) := |a x-1| ≤ 0.001 ∧ |b x-1| ≤ 0.001

lemma small_zero : SmallShape 0 := by norm_num [SmallShape,a,b]

lemma stretch_near {x : Shape} (h : SmallShape x) (y : E) :
    dist (stretchMap x y) y ≤ 0.001 * ‖y‖ := by
  have aux {s : ℝ} (hs : |s-1| ≤ 0.001) (t : ℝ) :
      (s*t-t)^2 ≤ 0.001^2*t^2 := by
    rw [← sub_one_mul, mul_pow,← sq_abs (s-1)]
    gcongr
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_eq_norm_sub,mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  fin_cases i <;> simp [stretchMap]
  · exact aux h.1 (y 0)
  · exact aux h.1 (y 1)
  · exact aux h.2 (y 2)

lemma step_unit (i : I) : ‖step 0 i‖ = 1 := by
  obtain ⟨U,hU⟩ := canonical
  rw [← hU,U.norm_map,std_unit]

lemma step_near {x : Shape} (h : SmallShape x) (i : I) : dist (step x i) (step 0 i) ≤ 0.001 := by
  simpa only [stretch_step,step_unit,mul_one] using stretch_near h (step 0 i)
end Mie.Star
