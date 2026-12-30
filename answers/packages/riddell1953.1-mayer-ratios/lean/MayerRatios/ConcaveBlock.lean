module

public import MayerRatios.ConcaveDefs

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The Fourier comparison for an interval of geometric weights. -/
theorem blockWave {n : ℕ} {w : ℕ → ℝ} (hw : Block n w) {y v : ℝ}
    (hy : 0 < y) (hp : n*y ≤ Real.pi) (hl : y ≤ v) (hu : v ≤ Real.pi) :
    ‖wave n w v‖ ≤ ‖wave n w y‖ := by sorry

end
end MayerRatios.Concave
