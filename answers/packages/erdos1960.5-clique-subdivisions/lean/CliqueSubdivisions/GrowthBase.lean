module

public import CliqueSubdivisions.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

/-- The last integer step up to normalized excess x. -/
def growthStep (n D b : ℕ) (x : ℝ) : ℕ :=
  ⌊(n:ℝ)/2 * (1 + (((D.factorial:ℝ)*b/n)^(1/(D:ℝ))/2) *
    (1 + x/(D * Real.sqrt b)))⌋₊

end CliqueSubdivisions
