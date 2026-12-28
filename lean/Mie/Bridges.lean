import Mie.LinkStress

noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
open Hcp Mie.Star
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
variable {m n A Q a c : ℝ} {F : Finset E} {p i k : E}

def bridgeSet (F : Finset E) (i k : E) :=
  (commonSites F i k).filter fun p => Edge i k ∧ (Horizontal F i k → ¬Horizontal F i p)

def bridge (F : Finset E) (A Q a c : ℝ) (i k : E) :=
  (if Horizontal F i k then capWeight a c else c) * (dist i k^2-targetSq F A Q i k)/2

def bridges (F : Finset E) (A Q a c : ℝ) (p : E) :=
  ∑ i ∈ first F p, ∑ k ∈ first F p,
    if p ∈ bridgeSet F i k then bridge F A Q a c i k else 0

def receivedBridge (n : ℝ) (F : Finset E) (A Q a c : ℝ) (i : E) :=
  ∑ k ∈ first F i, ((bridgeSet F i k).filter (fun p => Clear n F p 80)).card *
    bridge F A Q a c i k

def transferRow (F : Finset E) (A Q a c : ℝ) (i : E) :=
  ∑ k ∈ first F i, (if Horizontal F i k then capWeight a c else 2*c) *
      (dist i k^2-targetSq F A Q i k)

lemma bridge_total (n A Q a c : ℝ) (F : Finset E) :
    (∑ p ∈ F, if Clear n F p 80 then bridges F A Q a c p else 0) =
    ∑ i ∈ F, receivedBridge n F A Q a c i := by
  simp only [bridges,ite_sum_zero]
  rw [first_comm]
  apply sum_congr rfl
  intro i _
  have eq (p) (_ : p ∈ first F i) :
      (∑ k ∈ first F p, if Clear n F p 80 then
        (if p ∈ bridgeSet F i k then bridge F A Q a c i k else 0) else 0) =
      ∑ k ∈ first F i, if p ∈ (bridgeSet F i k).filter (fun q => Clear n F q 80)
        then bridge F A Q a c i k else 0 := by
    let g := fun k => if p ∈ (bridgeSet F i k).filter (fun q => Clear n F q 80)
      then bridge F A Q a c i k else 0
    have sub (k) (h : p ∈ (bridgeSet F i k).filter (fun q => Clear n F q 80)) :
        k ∈ F → (k ∈ first F p ∧ k ∈ first F i) := by
      intro hk
      have t := mem_filter.mp (mem_filter.mp h).1
      exact ⟨(edge_first hk).mpr (in_common.mp t.1).2.2.symm,(edge_first hk).mpr t.2.1⟩
    have u (q) (b : q = i ∨ q = p) : ∑ k ∈ first F q, g k = ∑ k ∈ F, g k := by
      apply sum_subset (show first F q ⊆ F from fun _ t => (first_mem.mp t).1.2)
      intro k hk hn
      exact ite_eq_right (fun t => hn (by rcases b with rfl|rfl; exact (sub k t hk).2; exact (sub k t hk).1))
    simp only [← ite_and]
    have e : (∑ k ∈ first F p, if Clear n F p 80 ∧ p ∈ bridgeSet F i k then
        bridge F A Q a c i k else 0) = ∑ k ∈ first F p, g k := by
      simp only [g,mem_filter,and_comm]
    rw [e]
    change _ = ∑ k ∈ first F i, g k
    exact (u p (.inr rfl)).trans (u i (.inl rfl)).symm
  rw [sum_congr rfl eq,sum_comm,receivedBridge]
  apply sum_congr rfl
  intro k _
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
    (show (bridgeSet F i k).filter (fun p => Clear n F p 80) ⊆ first F i from
      fun _ h => (mem_inter.mp (mem_filter.mp (mem_filter.mp h).1).1).1),sum_const,nsmul_eq_mul]

lemma Star.Hex.bridge_count (f : Hex F i) (hk : k ∈ first F i) :
    (bridgeSet F i k).card = if Horizontal F i k then 2 else 4 := by
  obtain ⟨j,rfl⟩ := f.get hk
  have eq : bridgeSet F i (f.v j) =
      (univ.filter fun u => D true j u = 9 ∧ (j < 6 → ¬u < 6)).image f.v := by
    ext p
    rw [bridgeSet,mem_filter,in_common,mem_image]
    constructor
    · rintro ⟨⟨hm,ei,ek⟩,_,t⟩
      obtain ⟨u,rfl⟩ := f.toFan.index hm ei
      rw [f.flat,f.flat] at t
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,by rw [← f.hex]; exact f.bond.mp ek,t⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      rw [f.flat,f.flat]
      exact ⟨⟨(f.radial u).1,(f.radial u).2,f.bond.mpr (by rw [f.hex]; exact (mem_filter.mp hu).2.1)⟩,
        (f.radial j).2,(mem_filter.mp hu).2.2⟩
  rw [eq,card_image_of_injective _ f.inj,f.flat]
  convert (show ∀ j : I, (univ.filter fun u => D true j u = 9 ∧ (j < 6 → ¬u < 6)).card =
    if j < 6 then 2 else 4 by decide +kernel) j using 1
  congr 1

lemma bridge_exact (s : Steep m n) (hp : p ∈ F) (hd : Clear n F p 82) (a c A Q : ℝ) :
    receivedBridge n F A Q a c p = transferRow F A Q a c p := by
  obtain ⟨g,hg⟩ := hd.fan (by norm_num) Ground.l12 s hp
  let f : Hex F p := ⟨g,hg⟩
  apply sum_congr rfl
  intro k hk
  have t : (bridgeSet F p k).filter (fun q => Clear n F q 80) = bridgeSet F p k :=
    filter_true_of_mem fun q hq => hd.restrict q (by
      linarith [(in_common.mp (mem_filter.mp hq).1).2.1.2])
  rw [t,f.bridge_count hk,bridge]
  split <;> push_cast <;> ring

def disturbed (n : ℝ) (F : Finset E) (p : E) := exceptions n F p 82

lemma disturbed_nn (n : ℝ) (F : Finset E) (p : E) : 0 ≤ disturbed n F p :=
  exception_nn n F p 82

lemma disturbed_one (hd : ¬Clear n F p 82) : 1 ≤ disturbed n F p := exception_one hd

lemma bridge_lower (s : Steep m n) (hp : p ∈ F) (A Q : ℝ)
    (ha : |a| ≤ 1e-6*lip n) (hc : |c| ≤ 1e-6*lip n) :
    (if Clear n F p 80 then transferRow F A Q a c p else 0) -
      12*work n A Q F p - 0.001*lip n^2*disturbed n F p ≤ receivedBridge n F A Q a c p := by
  have e := mul_nonneg (sq_nonneg (lip n)) (disturbed_nn n F p)
  have w := work_nn n A Q F p
  by_cases ht : Clear n F p 82
  · rw [ite_eq_left (ht.restrict p (by norm_num)),bridge_exact s hp ht]
    linarith only [e,w]
  have u := mul_le_mul_of_nonneg_left (disturbed_one ht) (sq_nonneg (lip n))
  by_cases hd : Clear n F p 78
  · obtain ⟨g,hg⟩ := hd.fan (by norm_num) Ground.l12 s hp
    let f : Hex F p := ⟨g,hg⟩
    have k := hd.1.self hp (by norm_num)
    have l (i) (hi : i ∈ first F p) :
        (if Clear n F p 80 then (if Horizontal F p i then capWeight a c else 2*c) *
          (dist p i^2-targetSq F A Q p i) else 0) -
          (dist p i^2-targetSq F A Q p i)^2 - 0.00001*lip n^2 ≤
        ((bridgeSet F p i).filter (fun q => Clear n F q 80)).card * bridge F A Q a c p i := by
      let t : ℝ := ((bridgeSet F p i).filter (fun q => Clear n F q 80)).card
      let y := dist p i^2-targetSq F A Q p i
      let r := (if Horizontal F p i then capWeight a c else c)
      let z := (if Clear n F p 80 then (if Horizontal F p i then capWeight a c else 2*c) else 0)
      have tb : t ≤ 4 := by
        unfold t
        exact_mod_cast (card_filter_le _ _).trans (show (bridgeSet F p i).card ≤ 4 by
          rw [f.bridge_count hi]; split <;> decide)
      have t0 : 0 ≤ t := Nat.cast_nonneg _
      have rb : |r| ≤ 3e-6*lip n := by
        unfold r capWeight; split <;> rw [abs_le] <;> constructor <;>
          linarith only [abs_le.mp ha,abs_le.mp hc,lip_nn n]
      have zb : |z| ≤ 3e-6*lip n := by
        unfold z capWeight; split_ifs <;> rw [abs_le] <;> constructor <;>
          linarith only [abs_le.mp ha,abs_le.mp hc,lip_nn n]
      have b : |z-t*r/2| ≤ 1e-5*lip n := by
        apply (abs_sub _ _).trans
        rw [abs_div,abs_mul,abs_of_nonneg t0,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith only [mul_le_mul tb rb (abs_nonneg _) (by norm_num),zb,lip_nn n]
      have v := pow_le_pow_left₀ (abs_nonneg _) b 2
      rw [sq_abs] at v
      rw [show (if Clear n F p 80 then (if Horizontal F p i then capWeight a c else 2*c) *
        (dist p i^2-targetSq F A Q p i) else 0) = z*y by unfold z y; split_ifs <;> simp]
      change z*y-y^2-0.00001*lip n^2 ≤ t*(r*y/2)
      linarith only [sq_nonneg (y-(z-t*r/2)/2),v,sq_nonneg (lip n)]
    have l' := sum_le_sum l
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,k.1] at l'
    push_cast at l'
    rw [work,ite_eq_left k,transferRow,ite_sum_zero,receivedBridge]
    rw [work,ite_eq_left k] at w
    linarith only [l',u,w,sq_nonneg (lip n)]
  · rw [ite_eq_right (show ¬Clear n F p 80 from fun c => hd (c.restrict p (by norm_num)))]
    have z : receivedBridge n F A Q a c p = 0 := by
      apply sum_eq_zero
      intro i _
      have t : (bridgeSet F p i).filter (fun q => Clear n F q 80) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨b,d⟩ := mem_filter.mp hq
        exact hd (d.restrict p (by rw [dist_comm]; linarith [(in_common.mp (mem_filter.mp b).1).2.1.2]))
      rw [t,card_empty,Nat.cast_zero,zero_mul]
    linarith only [z,w,e]

end Mie
