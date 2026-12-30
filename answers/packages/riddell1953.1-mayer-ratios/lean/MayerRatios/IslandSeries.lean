module

public import MayerRatios.IslandLimit
public import MayerRatios.RodsSeries

@[expose] public section

namespace MayerRatios.Rods.Islands

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Local uniform convergence for a fixed finite law of marks. -/
theorem markConvergence {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (ν : Measure Label) [IsFiniteMeasure ν] (z : ℂ) :
    Tendsto (fun x : ℕ × ℂ => grand (ν.map (spread x.1)) τ none x.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (grand (ν.map base) τ none z)) := by sorry

/-- Every sufficiently thin approximation of a marked law having an upper-half-plane
zero has such a zero. -/
theorem markZeros {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (ν : Measure Label) [IsFiniteMeasure ν] {z : ℂ} (hz : 0 < z.im)
    (he : grand (ν.map base) τ none z = 0) :
    ∀ᶠ m in atTop, ∃ w : ℂ, 0 < w.im ∧ grand (ν.map (spread m)) τ none w = 0 := by sorry

end
end MayerRatios.Rods.Islands
