import Mie.TwoStep

/-! Common neighbours of a non-bonded pair. Their diameter follows
from the four bond lengths. Incidence bounds then require only a
single first-neighbour graph. -/
noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
set_option maxHeartbeats 1000000
open Mie.Star

def commonSites (F : Finset E) (u v : E) := first F u ∩ first F v

variable {F : Finset E} {p q u v y z : E} {m n : ℝ}

lemma in_common : y ∈ commonSites F u v ↔ y ∈ F ∧ Edge u y ∧ Edge v y := by
  rw [commonSites,mem_inter]
  constructor
  · rintro ⟨h,k⟩
    have hm := (first_mem.mp h).1.2
    exact ⟨hm,(edge_first hm).mp h,(edge_first hm).mp k⟩
  · rintro ⟨hm,h,k⟩
    exact ⟨(edge_first hm).mpr h,(edge_first hm).mpr k⟩

lemma common_sq (s : Steep m n) (hu : Good n F u) (hv : Good n F v)
    (hy : y ∈ commonSites F u v) (hz : z ∈ commonSites F u v) :
    dist u v^2 + dist y z^2 ≤ 4.00001 := by
  have h := Axis.double_sum (Axis.of u v) (Axis.of y z)
  simp only [Axis.four,Axis.plus_of,Axis.minus_of] at h
  have b {i j} (hg : Good n F i) (hj : j ∈ first F i) : dist i j ^ 2 ≤ 1.0000025 := by
    have hh := (abs_le.mp (hg.2 j hj)).2
    nlinarith [(delta_bounds s).2,dist_nonneg (x := i) (y := j)]
  obtain ⟨a,c⟩ := mem_inter.mp hy
  obtain ⟨d,e⟩ := mem_inter.mp hz
  linarith only [h,Axis.length u v,Axis.length y z,b hu a,b hv c,b hu d,b hv e,
    sq_nonneg ‖(Axis.of u v).c-(Axis.of y z).c‖]

namespace Star.Fan
variable (f : Fan F p) {a b : I}

lemma root_common (hp : p ∈ F) : p ∈ commonSites F (f.v a) (f.v b) :=
  in_common.mpr ⟨hp,(f.radial _).2.symm,(f.radial _).2.symm⟩

lemma common_good (hd : Deep n F p 7) (a : I) : Good n F (f.v a) :=
  hd _ (mem_filter.mpr ⟨(f.radial a).1,by linarith [(f.radial a).2.2]⟩)

lemma code_of_le (H : Ground.L12) (s : Steep m n) (hd : Deep n F p 5)
    (hp : p ∈ F) (h : dist (f.v a) (f.v b) ≤ 1.5) : D f.h a b ≤ 18 := by
  have ht := delta_bounds s
  have h' := f.compare hd H s hp ⟨ht.1.le,ht.2⟩ hd.local_error a b
  have hh : dist (std f.h a) (std f.h b) ≤ 1.51 := by linarith [abs_le.mp h']
  have hu : D f.h a b < 24 := by
    have hu : (D f.h a b:ℝ) < 24 := by
      nlinarith [std_sq f.h a b,dist_nonneg (x := std f.h a) (y := std f.h b)]
    exact_mod_cast hu
  have := (dist_codes f.h a b).2
  omega

lemma dist_of_code (H : Ground.L12) (s : Steep m n) (hd : Deep n F p 5)
    (hp : p ∈ F) (h : 24 ≤ D f.h a b) : 1.6 ≤ dist (f.v a) (f.v b) := by
  have ht := delta_bounds s
  have h' := f.compare hd H s hp ⟨ht.1.le,ht.2⟩ hd.local_error a b
  have hl : (24:ℝ) ≤ D f.h a b := by exact_mod_cast h
  have hh : 1.61 ≤ dist (std f.h a) (std f.h b) := by
    nlinarith [std_sq f.h a b,dist_nonneg (x := std f.h a) (y := std f.h b)]
  linarith [abs_le.mp h']

lemma common_adjacent (H : Ground.L12) (s : Steep m n) (hd : Deep n F p 7) (hp : p ∈ F)
    (h : 24 ≤ D f.h a b) (hy : y ∈ commonSites F (f.v a) (f.v b)) (hn : y ≠ p) :
    Edge p y := by
  have d := f.dist_of_code H s (hd.restrict _ (by norm_num)) hp h
  have bnd := common_sq s (f.common_good hd a) (f.common_good hd b) (f.root_common hp) hy
  refine ⟨hn.symm,?_⟩
  by_contra! h'
  have u := (hd.restrict p (r := 1.26) (by norm_num)).gap H s hp (in_common.mp hy).1 h'
  nlinarith [(delta_bounds s).2]

lemma common_erase (H : Ground.L12) (s : Steep m n) (hd : Deep n F p 7) (hp : p ∈ F)
    (h : 24 ≤ D f.h a b) :
    (commonSites F (f.v a) (f.v b)).erase p =
      (univ.filter (fun i : I => D f.h a i = 9 ∧ D f.h b i = 9)).image f.v := by
  ext z
  rw [mem_erase,mem_image]
  constructor
  · rintro ⟨hn,hz⟩
    obtain ⟨m,u,v⟩ := in_common.mp hz
    obtain ⟨i,rfl⟩ := f.index m (f.common_adjacent H s hd hp h hz hn)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,f.bond.mp u,f.bond.mp v⟩,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨_,u,v⟩ := mem_filter.mp hi
    exact ⟨(f.radial i).2.1.symm,in_common.mpr ⟨(f.radial i).1,f.bond.mpr u,f.bond.mpr v⟩⟩

set_option maxRecDepth 8192 in
lemma common_counts : ∀ h a b, 24 ≤ D h a b →
    (univ.filter (fun i : I => D h a i = 9 ∧ D h b i = 9)).card =
      (if D h a b = 24 then 2 else if D h a b = 27 then 1 else 0) := by decide +kernel

lemma common_far (H : Ground.L12) (s : Steep m n) (hd : Deep n F p 7) (hp : p ∈ F)
    (h : 24 ≤ D f.h a b) :
    (commonSites F (f.v a) (f.v b)).card =
      (if D f.h a b = 24 then 3 else if D f.h a b = 27 then 2 else 1) := by
  rw [← card_erase_add_one (f.root_common hp),f.common_erase H s hd hp h,
    card_image_of_injective _ f.inj,common_counts _ _ _ h]
  split_ifs <;> rfl
end Star.Fan
end Mie
