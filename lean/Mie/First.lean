import Mie.Bond
import Mie.Removal
import Ground.Loss
noncomputable section
open scoped Classical
open Ground Finset
namespace Mie
variable {m n ρ : ℝ} {p q : E} {F : Finset E}

def around (F : Finset E) (p : E) (r : ℝ) := F.filter fun q => dist p q ≤ r
def first (F : Finset E) (p : E) := (F.erase p).filter fun q => dist p q ≤ 1.03
def extra (F : Finset E) (p : E) :=
  ((F.erase p).filter fun q => ¬ dist p q ≤ 1.03).filter fun q => dist p q ≤ 1.2
def outer (F : Finset E) (p : E) :=
  ((F.erase p).filter fun q => ¬ dist p q ≤ 1.03).filter fun q => ¬ dist p q ≤ 1.2

def loss (m n : ℝ) (F : Finset E) (p : E) := ∑ q ∈ first F p, (1 + V m n (dist p q))
def stretch (F : Finset E) (p : E) := ∑ q ∈ first F p, (dist p q - 1)
def Good (n : ℝ) (F : Finset E) (p : E) :=
  (first F p).card = 12 ∧ ∀ q ∈ first F p, |dist p q-1| ≤ δ n

lemma first_mem : q ∈ first F p ↔ (q ≠ p ∧ q ∈ F) ∧ dist p q ≤ 1.03 := by
  simp only [first,mem_filter,mem_erase]
lemma extra_mem : q ∈ extra F p ↔ ((q ≠ p ∧ q ∈ F) ∧ 1.03 < dist p q) ∧ dist p q ≤ 1.2 := by
  simp only [extra,mem_filter,mem_erase,not_le]
lemma first_dist (ha : Apart 0.99 F) (hp : p ∈ F) (hq : q ∈ first F p) :
    0.99 ≤ dist p q :=
  ha hp (first_mem.mp hq).1.2 (first_mem.mp hq).1.1.symm

lemma loss_nn (s : Steep m n) (F : Finset E) (p : E) : 0 ≤ loss m n F p :=
  sum_nonneg fun _ h => by linarith [well s (dist_pos.mpr (first_mem.mp h).1.1.symm)]

lemma loss_edge (s : Steep m n) (hq : q ∈ first F p) :
    1 + V m n (dist p q) ≤ loss m n F p :=
  single_le_sum (f := fun y => 1 + V m n (dist p y))
    (fun _ h => by linarith [well s (dist_pos.mpr (first_mem.mp h).1.1.symm)]) hq

lemma loss_sq (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F) :
    600 * ∑ q ∈ first F p, (dist p q - 1)^2 ≤ loss m n F p := by
  rw [mul_sum]
  exact sum_le_sum (fun _ h => (bond_loss s (first_dist ha hp h) (first_mem.mp h).2).1)

lemma loss_linear (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F) :
    16 * stretch F p - (first F p).card * 0.04 ≤ loss m n F p := by
  have h := sum_le_sum (s := first F p) (fun _ h =>
    (bond_loss s (first_dist ha hp h) (first_mem.mp h).2).2)
  rwa [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h

lemma loss_large (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F)
    (hs : (first F p).card = 12) {t : ℝ} (ht : 0 ≤ t) (h : 12*t < stretch F p) :
    600 * t^2 ≤ loss m n F p := by
  have he : ∃ q ∈ first F p, t < dist p q - 1 := by
    by_contra! hb
    have u := sum_le_sum hb
    rw [sum_const,nsmul_eq_mul,hs] at u
    push_cast at u
    exact h.not_ge u
  obtain ⟨q,hq,hd⟩ := he
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hd.le 2) (by norm_num)).trans
    ((bond_loss s (first_dist ha hp hq) (first_mem.mp hq).2).1.trans (loss_edge s hq))

lemma crowded (H : L12) (s : Steep m n) (ha : Apart 0.99 F) (hp : p ∈ F)
    (hk : 13 ≤ (first F p).card) :
    (first F p).card + 0.23 + 0.1 * loss m n F p + 0.1 ≤ 12 + loss m n F p := by
  have hw := weighted H p (by norm_num : (0:ℝ)<0.99) (first F p)
    (ha.mono (fun _ h => (first_mem.mp h).1.2))
    (fun _ h => ⟨first_dist ha hp h,by linarith [(first_mem.mp h).2]⟩)
  have ht := loss_linear s ha hp
  unfold stretch at ht
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at ht hw
  have hb : (13:ℝ) ≤ (first F p).card := by exact_mod_cast hk
  linarith only [ht,hw,hb]

lemma extra_radius (H : L12) (hp : p ∈ F) (hk : (first F p).card = 12)
    (hρ : 0.99 ≤ ρ) (ha : Apart ρ (around F p 1.2)) (hq : q ∈ extra F p) :
    1.26 * ρ - 12*(1-ρ) - stretch F p ≤ dist p q := by
  obtain ⟨⟨⟨hne,hm⟩,hd⟩,hu⟩ := extra_mem.mp hq
  let A := insert q (first F p)
  have hs (z) (h : z ∈ A) : z ∈ around F p 1.2 ∧ z ≠ p := by
    rcases mem_insert.mp h with rfl|h
    · exact ⟨mem_filter.mpr ⟨hm,hu⟩,hne⟩
    obtain ⟨⟨hn,hz⟩,he⟩ := first_mem.mp h
    exact ⟨mem_filter.mpr ⟨hz,by linarith⟩,hn⟩
  have hw := weighted H p (by linarith : 0 < ρ) A (ha.mono (fun _ h => (hs _ h).1))
    (fun _ h => ⟨ha (mem_filter.mpr ⟨hp,by norm_num⟩) (hs _ h).1 (hs _ h).2.symm,
      by linarith [(mem_filter.mp (hs _ h).1).2]⟩)
  have hn : q ∉ first F p := fun h => hd.not_ge (first_mem.mp h).2
  rw [show A = insert q (first F p) from rfl,sum_insert hn,
    sum_sub_distrib,sum_const,nsmul_eq_mul,hk] at hw
  unfold stretch
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hk]
  push_cast at *
  linarith
end Mie
