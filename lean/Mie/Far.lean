import Mie.NearLoss
noncomputable section
open scoped Classical
open Ground Finset
namespace Mie
variable {m n R : ℝ} {p q : E} {F : Finset E}

def Deep (n : ℝ) (F : Finset E) (p : E) (R : ℝ) :=
  ∀ q ∈ around F p R, Good n F q

def nearbyBad (n : ℝ) (F : Finset E) (p : E) (R : ℝ) :=
  ∑ q ∈ around F p R, bad n F q

def tail (m n : ℝ) (F : Finset E) (p : E) :=
  ∑ q ∈ outer F p, V m n (dist p q)

def retained (m n : ℝ) (F : Finset E) (p : E) :=
  if Deep n F p 30 then tail m n F p else 0

lemma nearby_nn (n : ℝ) (F : Finset E) (p : E) (R : ℝ) : 0 ≤ nearbyBad n F p R :=
  sum_nonneg fun _ _ => bad_nn _ _ _

lemma shallow (h : ¬Deep n F p R) : 1 ≤ nearbyBad n F p R := by
  unfold Deep at h
  push Not at h
  obtain ⟨q,hq,hn⟩ := h
  have u : bad n F q ≤ nearbyBad n F p R :=
    single_le_sum (fun y _ => bad_nn n F y) hq
  rwa [bad,ite_eq_right hn] at u

lemma outer_mem : q ∈ outer F p ↔ q ∈ F ∧ 1.2 < dist p q := by
  simp only [outer,mem_filter,mem_erase,not_le]
  constructor
  · exact fun h => ⟨h.1.1.2,h.2⟩
  · rintro ⟨hm,hd⟩
    have hn : q ≠ p := fun e => by rw [e,dist_self] at hd; norm_num at hd
    exact ⟨⟨⟨hn,hm⟩,by linarith⟩,hd⟩

lemma Deep.self (h : Deep n F p R) (hp : p ∈ F) (hR : 0 ≤ R) : Good n F p :=
  h _ (mem_filter.mpr ⟨hp,by simpa⟩)

lemma Deep.restrict (hd : Deep n F p R) (q : E) {r : ℝ} (h : dist p q + r ≤ R) :
    Deep n F q r := by
  intro y hy
  obtain ⟨hm,hu⟩ := mem_filter.mp hy
  exact hd y (mem_filter.mpr ⟨hm,by linarith [dist_triangle p q y]⟩)

lemma Deep.separation (hd : Deep n F p R) (s : Steep m n) :
    Apart (1-δ n) (around F p R) := by
  intro y hy z hz hn
  by_cases h : dist y z ≤ 1.03
  · have e := (hd y hy).2 z (first_mem.mpr ⟨⟨hn.symm,(mem_filter.mp hz).1⟩,h⟩)
    change 1-δ n ≤ dist y z
    linarith [(abs_le.mp e).1]
  · exact le_trans (by linarith [(delta_bounds s).1] : 1-δ n ≤ 1.03) (le_of_not_ge h)

/-- The long-edge gap uses the actual separation in the local ball. -/
theorem Deep.gap (hd : Deep n F p 1.26) (H : L12) (s : Steep m n)
    (hp : p ∈ F) (hq : q ∈ F) (hi : 1.03 < dist p q) :
    1.26 - 25.26 * δ n ≤ dist p q := by
  have hg := hd.self hp (by norm_num)
  have hb := delta_bounds s
  by_contra! h
  let A := insert q (first F p)
  have hm (y) (hy : y ∈ A) : y ∈ around F p 1.26 ∧ y ≠ p ∧ dist p y ≤ 1.26*(1-δ n) := by
    rcases mem_insert.mp hy with rfl|hy
    · exact ⟨mem_filter.mpr ⟨hq,by linarith⟩,fun e => by
        rw [e,dist_self] at hi; norm_num at hi,by linarith⟩
    obtain ⟨⟨ne,m⟩,u⟩ := first_mem.mp hy
    exact ⟨mem_filter.mpr ⟨m,by linarith⟩,ne,by linarith⟩
  have ha := hd.separation s
  have hw := weighted H p (by linarith : 0 < 1-δ n) A (ha.mono (fun _ h => (hm _ h).1))
    (fun _ hy => ⟨ha (mem_filter.mpr ⟨hp,by norm_num⟩) (hm _ hy).1 (hm _ hy).2.1.symm,
      (hm _ hy).2.2⟩)
  have hn : q ∉ first F p := fun h => hi.not_ge (first_mem.mp h).2
  rw [show A = insert q (first F p) from rfl,sum_insert hn,
    sum_sub_distrib,sum_const,nsmul_eq_mul,hg.1] at hw
  have ht := hg.small
  rw [stretch,sum_sub_distrib,sum_const,nsmul_eq_mul,hg.1] at ht
  push_cast at hw ht
  linarith

set_option maxRecDepth 4096 in
lemma tail_bound (s : Steep m n) (ha : Apart 0.99 F) (hr : 1 ≤ R)
    (hl : ∀ q ∈ outer F p, R ≤ dist p q) {c : ℝ}
    (hc : 251 * R^3 ≤ c*0.99^3*R^200) : -c ≤ tail m n F p := by
  have ht : Apart 0.99 (outer F p) := ha.mono (fun _ h => (outer_mem.mp h).1)
  have u := dyadic (by decide : 100 ≤ 200) (by norm_num) (by linarith) ht hl
  have h : ∑ q ∈ outer F p, -(2 / dist p q ^ 200) ≤ tail m n F p := by
    apply sum_le_sum
    intro q hq
    rw [← neg_div]; exact far200 s (hr.trans (hl q hq))
  rw [sum_neg_distrib] at h
  apply le_trans _ h
  rw [neg_le_neg_iff]
  exact le_of_mul_le_mul_right
    (le_of_mul_le_mul_right (u.trans hc) (pow_pos (zero_lt_one.trans_le hr) _)) (by norm_num)

lemma deep_tail (H : L12) (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F)
    (hd : Deep n F p 1.26) : -6e-18 ≤ tail m n F p := by
  apply tail_bound s ha (R := 1.259) (by norm_num) _ (by norm_num)
  intro q hq
  obtain ⟨hm,hu⟩ := outer_mem.mp hq
  linarith only [hd.gap H s hp hm (by linarith), (delta_bounds s).2]

lemma drop_tail (H : L12) (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F) :
    retained m n F p - 7e-14 * nearbyBad n F p 1.26 - 6e-18 * nearbyBad n F p 30 ≤
    tail m n F p := by
  rw [retained]
  split
  · linarith only [nearby_nn n F p 1.26,nearby_nn n F p 30]
  · next h =>
    by_cases hd : Deep n F p 1.26
    · linarith only [shallow h,nearby_nn n F p 1.26,deep_tail H s ha hp hd]
    have t : -7e-14 ≤ tail m n F p := tail_bound s ha (R := 1.2) (by norm_num)
      (fun q hq => (outer_mem.mp hq).2.le) (by norm_num)
    linarith only [t,shallow hd,nearby_nn n F p 30]

lemma retained_floor (H : L12) (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F) :
    -6e-18 ≤ retained m n F p := by
  rw [retained]
  split
  · next hd => exact deep_tail H s ha hp (hd.restrict p (by norm_num))
  · norm_num
end Mie
