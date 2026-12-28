import Ground.Tables

/-! Finite incidence facts for the two shells. The last implication closes
two squares by inspecting the graph at one end of a diagonal. -/
namespace Mie.Star
open Ground.Star
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

lemma diag_zero : ∀ h i, D h i i = 0 := by decide +kernel
lemma distinct : ∀ h i j, i ≠ j → D h i j = 9 ∨ 9 < D h i j := by decide +kernel
lemma through : ∀ h i j, D h i j = 18 → ∀ k, D h i k = 9 → D h j k = 9 →
    ∃ l, D h i l = 9 ∧ D h j l = 9 ∧ D h k l = 18 := by decide +kernel

lemma next_two : ∀ h k i, D h k i = 9 →
    ∃ a b, a ≠ b ∧ D h k a = 9 ∧ D h k b = 9 ∧
      (D h i a = 9 ∨ D h i a = 18) ∧ (D h i b = 9 ∨ D h i b = 18) := by decide +kernel

lemma join_squares : ∀ h o i, D h o i = 9 → ∀ j, D h o j = 9 → D h i j = 18 →
    ∀ k, D h i k = 9 → D h o k = 18 → ∀ l, D h j l = 9 → D h o l = 18 →
    D h k j = 9 ∨ D h i l = 9 := by decide +kernel

end Mie.Star
