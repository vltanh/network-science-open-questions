module
public import CliqueSubdivisions.BranchBase
@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Bare

def close {n : ℕ} (B J : ℕ) (S : EdgeSet n) : Prop :=
  let G := host S
  ∃ d : ℕ, 3 ≤ d ∧ supply G d ≤ B ∧ ∃ x y, x ∈ core G ∧ y ∈ core G ∧ x ≠ y ∧
    d ≤ (nbr G (core G) x).card ∧ d ≤ (nbr G (core G) y).card ∧ Nonempty (Route G x y J)

def shortBound (B D J : ℕ) (A Q : ℝ) :=
  (B:ℝ)^2 * ((D:ℝ)^2 / (A-2*J-1) * ∑ j ∈ range J, (1+Q/(A-2*J-1))^j)

end CliqueSubdivisions.Bare
