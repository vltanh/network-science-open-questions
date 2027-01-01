module

public import CliqueSubdivisions.GrowingBracketDefs
public import CliqueSubdivisions.BareRegularDefs

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Bare
noncomputable section

/-- Relative scale estimates for the core volume and surplus. -/
def AtScale {n : ℕ} (z ξ : ℝ) (S : EdgeSet n) : Prop :=
  (1-ξ)*surplusScale n z/z ≤ volume S ∧
  (volume S:ℝ) ≤ (1+ξ)*surplusScale n z/z ∧
  (1-ξ)*surplusScale n z/6 ≤ coreSurplus S ∧
  (coreSurplus S:ℝ) ≤ (1+ξ)*surplusScale n z/6

end

end CliqueSubdivisions.GrowingPivot.Bracket
