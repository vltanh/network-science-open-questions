module

public import CliqueSubdivisions.ArmsSuppress
public import CliqueSubdivisions.SimplicityAssignment

@[expose] public section

namespace CliqueSubdivisions.Separation

open Finset Simplicity
open scoped BigOperators Classical

noncomputable section

variable {s m : ℕ}

/-- A simple path of positive length at most J in the paired word. -/
def short (v : Word s m) (π : Shuffle m) (x y : Fin s) (J : ℕ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ j ≤ J ∧ ∃ p : ℕ → Fin s, p 0 = x ∧ p j = y ∧
    Set.InjOn p (Set.Iic j) ∧ ∀ a < j, ∃ i, v i = p a ∧ v (mate π i) = p (a+1)

def excess (v : Word s m) : ℝ :=
  ∑ x, (freq v x : ℝ) * ((freq v x : ℝ) - 2)

end

end CliqueSubdivisions.Separation
