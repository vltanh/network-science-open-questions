module

public import MayerRatios.Defs

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Numerator of the Laplace transform of one gap. -/
def B (h p : ℝ) (s : ℂ) : ℂ :=
  p * Complex.exp (-s) + (1-(p:ℂ)) * Complex.exp (-(1+(h:ℂ))*s)

/-- Characteristic function of the renewal equation. -/
def H (h p : ℝ) (z s : ℂ) : ℂ := s - z * B h p s

end
end MayerRatios.Barrier
