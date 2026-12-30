module

public import DiameterThree.Robust
public import DiameterThree.Saving

@[expose] public section
open Finset Matrix
open scoped Classical
noncomputable section

namespace DiameterThree

variable {V : Type} [Fintype V]

/-- The saving has a uniform deficit of order at least the square root of the degree. See `thm:savingDefect`. -/
theorem savingDefect (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ n : ℕ,
      (savings Witness n D : ℝ) + (1 / Real.sqrt 8 - ε) * Real.sqrt D ≤ moore D := by
  exact Saving.savingDefect robustMoore ε hε

/-- At Moore order the number of added edges grows at least as D to the power 3/2. See `thm:mooreCost`. -/
theorem mooreCost (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
      Fintype.card V = moore D → Bounded G D → Three (G ⊔ H) →
      (1 / (2 * Real.sqrt 8) - ε) * D * Real.sqrt D ≤ (#H.edgeFinset : ℝ) := by
  exact Saving.mooreCost robustMoore ε hε

end DiameterThree
end
