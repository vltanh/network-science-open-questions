module

public import MayerRatios.Sphere
public import MayerRatios.Tilings
public import MayerRatios.Region

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Positive activity, with no assumption of analyticity at high activity. -/
theorem thermodynamic {d : ℕ} (_hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    (∀ t, Tendsto (fun N => boxPressure f N t) atTop (𝓝 (physicalPressure f t))) ∧
    (∀ t, 0 ≤ physicalPressure f t ∧ physicalPressure f t ≤ Real.exp t) ∧
    ConvexOn ℝ Set.univ (physicalPressure f) := by
  have hU : Physical.Unions f := domainUnion hf
  refine ⟨Physical.limit hf hU,fun t => ?_,Physical.convex hf hU⟩
  have h := Physical.limit hf hU t
  exact ⟨ge_of_tendsto' h fun N => (Physical.on_cubes hf N t).1,
    le_of_tendsto' h fun N => (Physical.on_cubes hf N t).2⟩

/-- The positive-activity pressure coincides with the signed Mayer series through its radius. -/
theorem pressureSeries {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (t : ℝ) (ht : Real.exp t ≤ radius f) :
    HasSum (fun n => graphMayer f n * Real.exp t ^ n) (physicalPressure f t) := by
  exact Physical.pressureSeries thermodynamic hd hf t ht

end
end MayerRatios
