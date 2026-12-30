module

public import MayerRatios.FocalScale

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

/-- The reciprocal of the activity has negative imaginary part on the approach. -/
theorem upper_approach :
    ∀ᶠ L : ℝ in atTop,
      (∀ y ∈ Set.Ioc (0:ℝ) Real.pi, (tilt L (vertical 2 y)).im < 0) ∧
      (∀ x ∈ Set.Icc (Real.log 2) 2, (tilt L (horizontal x)).im < 0) := by sorry

end
end MayerRatios.Focal
