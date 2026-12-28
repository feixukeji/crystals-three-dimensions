import Mie.Differences

noncomputable section
open Real
namespace Mie
set_option maxHeartbeats 1000000

/-- Linear interpolation from the two central samples with a uniform
bound on the second difference throughout the segment. -/
private lemma forward_line {B L : ℝ} {f : ℤ → ℝ} (_hB : 0 ≤ B) (hL : 0 ≤ L)
    (h₀ : |f 0| ≤ B) (h₁ : |f (-1)| ≤ B) (k : ℕ)
    (h : ∀ j : ℤ, 0 ≤ j → j < (k:ℤ) → |f (j+1)+f (j-1)-2*f j| ≤ L) :
    |f k| ≤ (2*(k:ℝ)+1)*B+k*(k+1:ℝ)*L ∧
    |f k - f (k-1:ℤ)| ≤ 2*B+k*L := by
  induction k with
  | zero =>
    norm_num
    exact ⟨h₀,(abs_sub _ _).trans (by linarith)⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (fun j l u => h _ l (by omega))
    have d := h k (by omega) (by omega)
    have e : |f (k+1:ℤ)-f k| ≤ 2*B+(k+1:ℝ)*L := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp b,abs_le.mp d]
    push_cast
    refine ⟨?_,by simpa using e⟩
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp e,abs_le.mp a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hL,hL]

lemma interpolate_line {B L t : ℝ} (ht : 1 ≤ t) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (f : ℤ → ℝ) (P : ℤ → Prop)
    (conv : ∀ u v w : ℤ, u ≤ v → v ≤ w → P u → P w → P v)
    (h₀ : P 0) (h₁ : P (-1)) (a : |f 0| ≤ B) (b : |f (-1)| ≤ B)
    (h : ∀ j, P j → P (j+1) → P (j-1) → |f (j+1)+f (j-1)-2*f j| ≤ L)
    (x : ℤ) (hx : P x) (bound : |(x:ℝ)| ≤ 6*t) :
    |f x| ≤ 13*t*B+42*t^2*L := by
  have e (k : ℕ) (hk : (k:ℝ) ≤ 6*t) :
      (2*(k:ℝ)+1)*B+k*(k+1:ℝ)*L ≤ 13*t*B+42*t^2*L := by
    have u := mul_le_mul hk (by linarith : (k:ℝ)+1 ≤ 7*t) (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right u hL,
      mul_le_mul_of_nonneg_right (by linarith : 2*(k:ℝ)+1 ≤ 13*t) hB]
  rcases le_or_gt 0 x with h'|h'
  · let k := x.toNat
    have he : (k:ℤ) = x := by unfold k; omega
    have u (j : ℤ) (l : 0 ≤ j) (r : j < (k:ℤ)) := h j
      (conv 0 j x l (by omega) h₀ hx) (conv 0 (j+1) x (by omega) (by omega) h₀ hx)
      (conv (-1) (j-1) x (by omega) (by omega) h₁ hx)
    rw [← he]
    exact (forward_line hB hL a b k u).1.trans (e k (by
      rw [← Int.cast_natCast,he]; exact (le_abs_self _).trans bound))
  · let k := (-x-1).toNat
    have he : -1-(k:ℤ) = x := by unfold k; omega
    let g := fun j => f (-1-j)
    have u (j : ℤ) (l : 0 ≤ j) (r : j < (k:ℤ)) :
        |g (j+1)+g (j-1)-2*g j| ≤ L := by
      have p (v) (l : x ≤ v) (r : v ≤ 0) := conv x v 0 l r hx h₀
      have t₀ := h (-1-j) (p _ (by omega) (by omega)) (p _ (by omega) (by omega))
        (p _ (by omega) (by omega))
      unfold g
      rw [add_comm,show -1-(j-1) = -1-j+1 by omega,show -1-(j+1) = -1-j-1 by omega]
      exact t₀
    have r := (forward_line hB hL (f:=g) (by simpa [g]) (by simpa [g]) k u).1
    unfold g at r
    rw [he] at r
    have v : (k:ℝ) ≤ -(x:ℝ) := by exact_mod_cast (show (k:ℤ) ≤ -x by omega)
    exact r.trans (e k (v.trans ((neg_le_abs _).trans bound)))

lemma line_convex {a b c : ℝ} (ha : 0 ≤ a) {u v w : ℤ} (l : u ≤ v) (r : v ≤ w)
    (h₁ : a*(u:ℝ)^2+b*u ≤ c) (h₂ : a*(w:ℝ)^2+b*w ≤ c) : a*(v:ℝ)^2+b*v ≤ c := by
  rcases l.eq_or_lt with e|l
  · rwa [← e]
  have hl : (u:ℝ) < v := by exact_mod_cast l
  have hr : (v:ℝ) ≤ w := by exact_mod_cast r
  have t := sub_nonneg.mpr hr
  have z := sub_pos.mpr hl
  have h := sub_pos.mpr (hl.trans_le hr)
  apply le_of_mul_le_mul_left _ h
  linarith only [mul_le_mul_of_nonneg_left h₁ t,mul_le_mul_of_nonneg_left h₂ z.le,
    mul_nonneg ha (mul_nonneg h.le (mul_nonneg t z.le))]
end Mie
