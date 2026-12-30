module

public import MayerRatios.SoftBounds

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

/-- Normal convergence on any fixed polydisk for sufficiently close interactions. -/
theorem control (hb : b ∈ Set.Icc (3:ℝ) 6) (hM : 1 ≤ M) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f, Law f → distance b f < δ → Control b M ε f := by sorry

end
end MayerRatios.Soft
