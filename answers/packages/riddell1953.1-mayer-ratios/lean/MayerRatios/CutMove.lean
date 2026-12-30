module

public import MayerRatios.CutDefs
public import MayerRatios.SwitchPersistent

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

/-- A separation attained by distinct roots at an interior point can be increased. -/
theorem separate (κ : Fluid) (he : same κ s t) (hn : s ≠ t)
    {U : Set ℂ} (ho : IsOpen U) (hu : s ∈ U) :
    ∃ s' ∈ U, ∃ t', same κ s' t' ∧ t.re-s.re < t'.re-s'.re := by sorry

end
end MayerRatios.Cut
