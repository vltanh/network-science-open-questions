module

public import CliqueSubdivisions.Defs

@[expose] public section

namespace CliqueSubdivisions.Arrival

variable {r : ℕ}

/-- A coordinatewise nondecreasing count path, locally constant to the right. -/
def RegularCount (x : ℝ → Fin r → ℕ) : Prop :=
  Monotone x ∧ ∀ t : ℝ, ∃ s : ℝ, t < s ∧ ∀ u ∈ Set.Ico t s, x u = x t

/-- The paths agree after a time change fixing the endpoints with displacement at most ε. -/
def Matches (T ε : ℝ) (x y : ℝ → Fin r → ℕ) : Prop :=
  ∃ φ : ℝ ≃o ℝ, φ 0 = 0 ∧ φ T = T ∧ ∀ u ∈ Set.Icc 0 T,
    |φ u - u| ≤ ε ∧ x u = y (φ u)

end CliqueSubdivisions.Arrival
