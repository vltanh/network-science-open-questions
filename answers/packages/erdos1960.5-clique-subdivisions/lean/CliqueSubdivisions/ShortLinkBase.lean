module

public import CliqueSubdivisions.ArmsLaw

@[expose] public section

namespace CliqueSubdivisions.Short

open Finset Arms
open scoped BigOperators Classical

variable {I Ω : Type}

/-- A route with at most t matching edges, using the fixed pairs on Z between them. -/
inductive Link (M τ : I → I) (Z : Finset I) : I → I → ℕ → Prop
  | direct {i j : I} {t : ℕ} (h : M i = j) : Link M τ Z i j (t+1)
  | step {i j : I} {t : ℕ} (hz : M i ∈ Z)
      (h : Link M τ Z (τ (M i)) j t) : Link M τ Z i j (t+1)

end CliqueSubdivisions.Short
