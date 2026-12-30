module

public import MayerRatios.EnclosureRegion

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Counts Packing Shore

/-- Free samples with arbitrary real side length. The outer cube has a collar of width one. -/
theorem cubeSurfaceReal (L : ℝ) (hL : 1 ≤ L) (t : ℝ) :
    let p := physicalPressure hardCore t
    p ≤ logPartition hardCore (freeCube L) t / L^3 ∧
      logPartition hardCore (freeCube L) t / L^3 ≤ (1 + 2 / L)^3 * p := by sorry

end
end MayerRatios
