import Ground.Plane
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

open Finset
abbrev XY := ℤ × ℤ
def planeQ (a : XY) := a.1^2+a.2^2+a.1*a.2
def tri (r : ℤ) : Finset XY := {(r,r),(-2*r,r),(r,-2*r)}
def holes := tri 1 ∪ tri (-1)
def edges : Finset XY := {(3,0),(-3,0),(0,3),(0,-3),(3,-3),(-3,3)}
def Chart.node (c : Chart) (k : ℝ) (a : XY) := c.pt a.1 a.2 k

set_option maxRecDepth 4096 in
lemma small_table :
    ∀ a ∈ (Icc (-4:ℤ) 4 ×ˢ Icc (-4:ℤ) 4),
      (planeQ a = 3 → a ∈ holes) ∧ (planeQ a = 9 → a ∈ edges) := by decide +kernel

lemma small_code (a : XY) (h : planeQ a ≤ 9) :
    (planeQ a = 3 → a ∈ holes) ∧ (planeQ a = 9 → a ∈ edges) := by
  apply small_table
  have b (x : ℤ) (hx : x^2 ≤ 18) : -4 ≤ x ∧ x ≤ 4 := by
    constructor <;> by_contra! hc
    · nlinarith [show x ≤ -5 by omega]
    · nlinarith [show 5 ≤ x by omega]
  unfold planeQ at h
  rw [mem_product,mem_Icc,mem_Icc]
  exact ⟨b _ (by nlinarith [sq_nonneg (a.1+a.2)]),b _ (by nlinarith [sq_nonneg (a.1+a.2)])⟩

def Spaced (a b : XY) : Prop := 9 ≤ planeQ (a-b)
instance (a b : XY) : Decidable (Spaced a b) := inferInstanceAs (Decidable (9 ≤ planeQ (a-b)))

set_option maxRecDepth 8192 in
lemma cap_table : ∀ a ∈ holes, ∀ b ∈ holes, ∀ d ∈ holes, Spaced a b → Spaced a d →
    Spaced b d → ({a,b,d} : Finset XY) = tri 1 ∨ ({a,b,d} : Finset XY) = tri (-1) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 8192 in
lemma cap_full : ∀ a ∈ holes, ∀ b ∈ holes, ∀ d ∈ holes, ∀ e ∈ holes,
    Spaced a b → Spaced a d → Spaced b d → Spaced a e → Spaced b e → ¬ Spaced d e := by
  decide +kernel

variable {X : Set E} {c : Chart} {r : ℝ} {x y z : E}

def Above (c : Chart) (r : ℝ) (x : E) := ∃ i j k, c.pt i j k = x ∧ 1 ≤ k*r
def Touch (c : Chart) (X : Set E) (x : E) := x ∈ X ∧ dist c.o x = 1

lemma Chart.lower (p : Packing X) {a b d i j k : ℝ}
    (hx : c.pt a b d ∈ X) (hy : c.pt i j k ∈ X) (hn : c.pt a b d ≠ c.pt i j k) :
    9 ≤ D (a-i) (b-j) (d-k) := by
  nlinarith [p hx hy hn,c.ds a b d i j k]

lemma node_sq (c : Chart) (r : ℝ) (a : XY) :
    9*dist c.o (c.node r a)^2 = (planeQ a:ℝ)+6*r^2 := by
  simp [Chart.node,Chart.ds0,planeQ,D]

lemma node_sep (p : Packing X) {a b : XY}
    (hx : c.node r a ∈ X) (hy : c.node r b ∈ X) (hn : c.node r a ≠ c.node r b) :
    Spaced a b := by
  have t := Chart.lower p hx hy hn
  unfold Spaced planeQ
  simp only [D,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at t
  simp only [Prod.fst_sub,Prod.snd_sub]
  exact_mod_cast t

lemma above_triple (p : Packing X) (s : Sheet c X) (hr : r = 1 ∨ r = -1)
    (hx : Touch c X x) (hy : Touch c X y) (hz : Touch c X z)
    (ax : Above c r x) (ay : Above c r y) (az : Above c r z)
    (n : x ≠ y) (m : x ≠ z) (l : y ≠ z) :
    ∃ a ∈ holes, c.node r a = x := by
  obtain ⟨i,j,k,rfl,hk⟩ := ax
  obtain ⟨a,b,d,rfl,hd⟩ := ay
  obtain ⟨e,f,g,rfl,hg⟩ := az
  have u := c.ds0 i j k
  have v := c.ds0 a b d
  have w := c.ds0 e f g
  rw [hx.2] at u; rw [hy.2] at v; rw [hz.2] at w
  have u' := Chart.lower p hx.1 hy.1 n
  have v' := Chart.lower p hx.1 hz.1 m
  have w' := Chart.lower p hy.1 hz.1 l
  have h : (k+d+g)^2 ≤ 9 := by
    unfold D at *
    linarith only [u,v,w,u',v',w',D_nonneg (i+a+e) (j+b+f)]
  have eq : k = r := by rcases hr with rfl|rfl <;> nlinarith
  subst k
  have rr : r^2 = 1 := by rcases hr with rfl|rfl <;> norm_num
  have pr := s.cover p hx.1
  rcases pr with ⟨_,_,_,_,he⟩|⟨_,h'⟩
  · rw [he] at rr; norm_num at rr
  obtain ⟨a',b',t,_,hi,hj⟩ := h' rr
  let A : XY := (3*a'+t,3*b'+t)
  have ne : c.node r A = c.pt i j r := by simp [Chart.node,A,hi,hj]
  have q : planeQ A = 3 := by
    have hq := node_sq c r A
    rw [ne,hx.2,rr] at hq
    exact_mod_cast (show (planeQ A:ℝ) = 3 by linarith)
  exact ⟨A,(small_code A (by omega)).1 q,ne⟩

def side (F : Finset E) (c : Chart) (r : ℝ) := F.filter (Above c r)
def Cap (c : Chart) (X : Set E) (r : ℝ) (l : ℤ) :=
  ∀ a ∈ tri l, c.node r a ∈ X

lemma has_cap (p : Packing X) (s : Sheet c X) (hr : r = 1 ∨ r = -1)
    {F : Finset E} (ht : ∀ y ∈ F, Touch c X y) (b : 3 ≤ (side F c r).card) :
    (side F c r).card ≤ 3 ∧ (Cap c X r 1 ∨ Cap c X r (-1)) := by
  let B := side F c r
  have h {x : E} (hx : x ∈ B) : Touch c X x ∧ Above c r x :=
    ⟨ht x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have key {x y z : E} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
      (n : x ≠ y) (m : x ≠ z) (l : y ≠ z) :=
    above_triple p s hr (h hx).1 (h hy).1 (h hz).1 (h hx).2 (h hy).2 (h hz).2 n m l
  obtain ⟨x,hx,y,hy,z,hz,n,m,l⟩ := two_lt_card.mp (show 2 < B.card from b)
  obtain ⟨a,ha,rfl⟩ := key hx hy hz n m l
  obtain ⟨b,hb,rfl⟩ := key hy hx hz n.symm l m
  obtain ⟨d,hd,rfl⟩ := key hz hx hy m.symm l.symm n
  have u := (h hx).1.1
  have v := (h hy).1.1
  have w := (h hz).1.1
  have ab := node_sep p u v n
  have ad := node_sep p u w m
  have bd := node_sep p v w l
  constructor
  · refine le_trans (card_le_card ?_) (card_le_three (a := c.node r a)
      (b := c.node r b) (c := c.node r d))
    intro e he
    by_contra hen
    simp only [mem_insert,mem_singleton,not_or] at hen
    obtain ⟨j,hj,rfl⟩ := key he hx hy hen.1 hen.2.1 n
    have u' := (h he).1.1
    exact cap_full a ha b hb d hd j hj ab ad bd (node_sep p u u' (Ne.symm hen.1))
      (node_sep p v u' (Ne.symm hen.2.1)) (node_sep p w u' (Ne.symm hen.2.2))
  · have H (t : ℤ) (eq : ({a,b,d} : Finset XY) = tri t) : Cap c X r t := by
      intro j hj
      rw [← eq] at hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> assumption
    exact (cap_table a ha b hb d hd ab ad bd).imp (H _) (H _)

end Ground
