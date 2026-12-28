import Mie.Interior
import Mie.Rigidity

/-! Patches of a finite cut agree with patches of the periodic configuration. -/
noncomputable section
open scoped Classical
open Ground Finset
namespace Mie

variable {m n : ℝ} {x : Shape} {X : Set E} {F : Finset E} {p : E}

lemma Tiling.inner_patch (t : Tiling X F) {r k : ℕ} {i : Idx} {R : ℝ}
    (hr : {y ∈ X | dist p y ≤ R} ⊆ (t.cut r : Set E)) (hk : r ≤ k)
    (hi : i ∈ innerBox k r) :
    patch (t.cut k) (p+t.shift i) R = patch X p R := by
  ext z
  simp only [patch,Set.mem_ofPred_eq,add_right_comm p (t.shift i) z]
  exact ⟨fun h => ⟨h.1,(t.invariant i _).mp (t.sub k h.2)⟩,
    fun h => ⟨h.1,t.translate hk hi (hr ⟨h.2,by simpa [dist_eq_norm_sub] using h.1⟩)⟩⟩

end Mie
