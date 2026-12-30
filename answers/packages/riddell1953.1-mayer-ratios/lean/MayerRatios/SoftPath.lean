module

public import MayerRatios.SoftPressure
public import MayerRatios.SoftControl
public import MayerRatios.SoftInverse
public import MayerRatios.EveryShift

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

/-- A holomorphic upper continuation cannot have the pressure germ of a law close
to a sufficiently narrow gap. -/
theorem blocked :
    ∀ᶠ b : ℝ in 𝓝[>] 3, ∃ δ : ℝ, 0 < δ ∧ ∀ f, Law f → distance b f < δ →
      ¬ ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 < z.im ∨ ‖z‖ < r} ∧
        ∀ᶠ x : ℝ in 𝓝[>] 0, F x = (physicalPressure f (Real.log x) : ℂ) := by sorry

end
end MayerRatios.Soft
