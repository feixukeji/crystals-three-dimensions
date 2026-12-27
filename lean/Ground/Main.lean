import Ground.Complete
import Ground.Conventions
import Ground.Layers
import Ground.Annulus

/-! Final results, with no literature premise. -/
namespace Ground

theorem layersProved : Layers := layers l12 stars

theorem plusProved : ∀ a, Slack a → ∀ γ, 0 < γ →
    Result (1-a.d) (plus a γ) (-6) := groundPlus l12 stars

theorem explicitProved : Result 0.99965 explicitV (-6) := groundExplicit l12 stars

theorem minusProved : ∀ a, Slack a → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
    Result (1-a.d) (minus a ε) (-6-21*ε) := groundMinus l12 stars layersProved

end Ground

