import Ground.Grid

namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def allTree (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => f a
  | n+1 => allTree f (2*a) n && allTree f (2*a+1) n

lemma allTree_sound (f : ℕ → Bool) (n a i : ℕ)
    (h : allTree f a n) (l : a*2^n ≤ i) (r : i < (a+1)*2^n) : f i := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero,mul_one] at *
    rwa [show i=a by omega]
  | succ n ih =>
    simp only [allTree,Bool.and_eq_true] at h
    rw [pow_succ,← mul_assoc] at l r
    by_cases t : i < (2*a+1)*2^n
    · exact ih _ h.1 (by nlinarith) t
    · exact ih _ h.2 (by omega) (by nlinarith)

def decreasing (i : ℕ) := decide (18000 ≤ i) || decide (ic (i+1) ≤ ic i)
lemma dn0 : allTree decreasing 0 10 = true := by decide +kernel
lemma dn1 : allTree decreasing 1 10 = true := by decide +kernel
lemma dn2 : allTree decreasing 2 10 = true := by decide +kernel
lemma dn3 : allTree decreasing 3 10 = true := by decide +kernel
lemma dn4 : allTree decreasing 4 10 = true := by decide +kernel
lemma dn5 : allTree decreasing 5 10 = true := by decide +kernel
lemma dn6 : allTree decreasing 6 10 = true := by decide +kernel
lemma dn7 : allTree decreasing 7 10 = true := by decide +kernel
lemma dn8 : allTree decreasing 8 10 = true := by decide +kernel
lemma dn9 : allTree decreasing 9 10 = true := by decide +kernel
lemma dn10 : allTree decreasing 10 10 = true := by decide +kernel
lemma dn11 : allTree decreasing 11 10 = true := by decide +kernel
lemma dn12 : allTree decreasing 12 10 = true := by decide +kernel
lemma dn13 : allTree decreasing 13 10 = true := by decide +kernel
lemma dn14 : allTree decreasing 14 10 = true := by decide +kernel
lemma dn15 : allTree decreasing 15 10 = true := by decide +kernel
lemma dn16 : allTree decreasing 16 10 = true := by decide +kernel
lemma dn17 : allTree decreasing 17 10 = true := by decide +kernel
lemma checkDown (i : ℕ) (h : i < 18000) : decreasing i := by
  have e : ∀ a : Fin 18, allTree decreasing a.val 10 = true := by
    intro a
    fin_cases a
    · exact dn0
    · exact dn1
    · exact dn2
    · exact dn3
    · exact dn4
    · exact dn5
    · exact dn6
    · exact dn7
    · exact dn8
    · exact dn9
    · exact dn10
    · exact dn11
    · exact dn12
    · exact dn13
    · exact dn14
    · exact dn15
    · exact dn16
    · exact dn17
  apply allTree_sound decreasing 10 (i/1024) _ (e ⟨_,by omega⟩) <;> norm_num <;> omega

end Ground.Star
