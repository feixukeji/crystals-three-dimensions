import Mie.RelaxedCell
import Mie.Transport

noncomputable section
open scoped Classical RealInnerProductSpace
open Ground (E Rotation)
open Ground.Star Finset
namespace Mie
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {F : Finset E} {p q : E} {m n : ℝ}

def flatLink (F : Finset E) (p q : E) :=
  (commonSites F p q).filter (Horizontal F p)

namespace Star.Hex
variable (f : Hex F p)

private lemma link_count : ∀ i : I, ¬ i < 6 →
    (univ.filter (fun j => D true i j = 9)).card = 4 ∧
    (univ.filter (fun j => D true i j = 9 ∧ j < 6)).card = 2 := by decide +kernel

include f in
lemma size (hq : q ∈ F) (e : Edge p q) (h : ¬Horizontal F p q) :
    (commonSites F p q).card = 4 ∧ (flatLink F p q).card = 2 := by
  obtain ⟨i,rfl⟩ := f.index hq e
  have eq : commonSites F p (f.v i) = (univ.filter (fun j => D true i j = 9)).image f.v := by
    ext y
    rw [in_common,mem_image]
    constructor
    · rintro ⟨hm,hy,ei⟩
      obtain ⟨j,rfl⟩ := f.index hm hy
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [← f.hex]; exact f.bond.mp ei⟩,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(f.radial j).1,(f.radial j).2,f.bond.mpr (by rw [f.hex]; exact (mem_filter.mp hj).2)⟩
  rw [flatLink,eq,filter_image,filter_filter,card_image_of_injective _ f.inj,
    card_image_of_injective _ f.inj]
  simp only [f.flat] at h ⊢
  exact link_count i h

lemma side_edge (H : Ground.L12) (s : Steep m n) (hp : p ∈ F) (hd : Clear n F p 17)
    {i j : I} (e : Edge (f.v i) (f.v j)) :
    Horizontal F (f.v i) (f.v j) ↔ (i < 6 ↔ j < 6) := by
  have fan (l) : Nonempty (Hex F (f.v l)) := by
    obtain ⟨g,hg⟩ := (hd.restrict _ (r := 15) (by linarith [(f.radial l).2.2])).fan
      le_rfl H s (f.radial l).1
    exact ⟨⟨g,hg⟩⟩
  obtain ⟨g⟩ := fan i
  obtain ⟨u⟩ := fan j
  by_cases h : i < 6 ∨ j < 6
  · rw [f.move_type i hp g.toFan u.toFan e h]
    tauto
  obtain ⟨hi,hj⟩ := not_or.mp h
  have hn : ¬Horizontal F p (f.v i) := fun he => hi ((f.flat i).mp he)
  have hq := f.radial i
  obtain ⟨hc,ha⟩ := f.size hq.1 hq.2 hn
  have hb := (g.size hp hq.2.symm (mt Horizontal.swap.mp hn)).2
  let A := flatLink F p (f.v i)
  let B := flatLink F (f.v i) p
  have hdj : Disjoint A B := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨hy,hz⟩ := mem_filter.mp hz
    obtain ⟨k,rfl⟩ := f.get (mem_inter.mp hy).1
    obtain ⟨t⟩ := fan k
    exact hi (((f.move_type i hp g.toFan t.toFan (in_common.mp hy).2.2
      (.inr ((f.flat _).mp hz))).mp (mem_filter.mp hz').2).1)
  have eq : A ∪ B = commonSites F p (f.v i) := by
    apply eq_of_subset_of_card_le
    · apply union_subset (filter_subset _ _)
      unfold B flatLink
      rw [commonSites,inter_comm]
      exact filter_subset _ _
    · rw [hc,card_union_of_disjoint hdj,ha,hb]
  have hm : f.v j ∈ A ∪ B := by
    rw [eq]
    exact in_common.mpr ⟨(f.radial j).1,(f.radial j).2,e⟩
  have ht := (mem_filter.mp ((mem_union.mp hm).resolve_left
    (fun ha => hj ((f.flat _).mp (mem_filter.mp ha).2)))).2
  exact ⟨fun _ => iff_of_false hi hj,fun _ => ht⟩

end Star.Hex

def inclineSq (x : Shape) := (a x^2 + 2*b x^2)/3

namespace Star
variable {x : Shape}

lemma scaled_sq (x : Shape) (y : E) :
    ‖stretchMap x y‖^2 = a x^2 * ‖y‖^2 + (b x^2-a x^2)*(y 2)^2 := by
  simp [stretchMap,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  ring

def heightCode : I → ℤ := ![0,0,0,0,0,0,1,1,1,-1,-1,-1]

lemma step_height (i : I) : step 0 i 2 = (heightCode i : ℝ)*Mie.h := by
  fin_cases i <;> simp [step,u,v,w,d,b,heightCode] <;> ring

lemma step_length (x : Shape) (i : I) :
    ‖step x i‖^2 = if i < 6 then a x^2 else inclineSq x := by
  have hc : ∀ i, heightCode i ^ 2 = if i < 6 then 0 else 1 := by decide +kernel
  rw [← stretch_step,scaled_sq,step_unit,step_height,mul_pow,← Int.cast_pow,hc,
    Mie.h,Real.sq_sqrt (by norm_num)]
  split <;> norm_num [inclineSq]; ring

lemma step_pair (x : Shape) (i j : I) (he : D true i j = 9 ∨ D true i j = 18) :
    dist (step x i) (step x j) ^ 2 =
      if D true i j = 9 then (if i < 6 ↔ j < 6 then a x^2 else inclineSq x)
      else a x^2 + inclineSq x := by
  have tab : ∀ i j, D true i j = 9 ∨ D true i j = 18 →
      (heightCode i - heightCode j)^2 = if D true i j = 9 ∧ (i < 6 ↔ j < 6) then 0 else 1 :=
    by decide +kernel
  obtain ⟨U,hU⟩ := canonical
  have h := std_sq true i j
  rw [← U.isometry.dist_eq,hU,hU,dist_eq_norm_sub] at h
  rw [dist_eq_norm_sub,← stretch_step x i,← stretch_step x j,← map_sub,scaled_sq,h,PiLp.sub_apply,
    step_height,step_height,← sub_mul,mul_pow,← Int.cast_sub,← Int.cast_pow,tab i j he,
    Mie.h,Real.sq_sqrt (by norm_num)]
  rcases he with he|he
  · simp only [he,Nat.cast_ofNat,ite_true,true_and]
    unfold inclineSq; split <;> ring
  · norm_num [he,inclineSq]; ring

namespace Hex
variable (f : Hex F p) {σ : ℝ}

lemma lengths (H : Ground.L12) (s : Steep m n) (hp : p ∈ F) (hd : Clear n F p 17)
    (hs : 0 ≤ σ ∧ σ ≤ 0.00001) (h : SquaredFit F p (a x^2) (inclineSq x) σ) :
    (∀ i, |dist p (f.v i)^2 - ‖step x i‖^2| ≤ σ) ∧
    ∀ i j, D true i j = 9 ∨ D true i j = 18 →
      |dist (f.v i) (f.v j)^2 - dist (step x i) (step x j)^2| ≤ 7*σ := by
  constructor
  · intro i
    have t := h p (mem_filter.mpr ⟨hp,by norm_num⟩) _ (f.member i)
    simpa only [step_length,targetSq,f.flat] using t
  · intro i j he
    rw [step_pair x i j he]
    rcases he with he|he
    · have hb := f.bond.mpr (show D f.h i j = 9 by rw [f.hex,he])
      have t := h (f.v i) (mem_filter.mpr ⟨(f.radial i).1,by linarith [(f.radial i).2.2]⟩)
        _ ((edge_first (f.radial j).1).mpr hb)
      simp only [targetSq,f.side_edge H s hp hd hb] at t
      rw [ite_eq_left he]
      exact t.trans (by linarith [hs.1])
    · obtain ⟨u,hu,v,hv,k,hk,oc,_⟩ :=
        (hd.1.restrict p (r := 5) (by norm_num)).diagonal H s hp f.toFan
          (a := i) (b := j) (by rw [f.hex,he])
      obtain ⟨axes,ab,bc,ca⟩ := oc.relaxed H s hd h hp hk
        (first_mem.mp hu).1.2 (first_mem.mp hv).1.2 (f.radial i).1 (f.radial j).1
      rw [ite_eq_right (by omega : D true i j ≠ 9)]
      simpa only [Axis.plus_of,Axis.minus_of] using
        Axis.balanced_recover axes.cycle.cycle ca ab bc hs.2
end Hex
end Star
end Mie
