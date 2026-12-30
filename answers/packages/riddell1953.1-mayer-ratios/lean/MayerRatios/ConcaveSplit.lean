module

public import MayerRatios.ConcaveDefs

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- At a change of ratio, a two-sided perturbation can keep one Fourier value fixed. -/
theorem splitWeights {n : ℕ} {w : ℕ → ℝ} (hw : Weights n w) (y : ℝ) :
    Block n w ∨ ∃ d : ℕ → ℝ, (∃ i < n, d i ≠ 0) ∧ wave n d y = 0 ∧
      Weights n (w+d) ∧ Weights n (w-d) := by sorry

end
end MayerRatios.Concave
