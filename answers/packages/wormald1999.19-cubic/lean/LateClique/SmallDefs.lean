module

public import LateClique.Process

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

-- BEGIN SMALL COMPONENT DEFINITIONS
namespace LateClique

variable {V : Type} [Fintype V]

/-- The exterior active vertices are independent and each needs one edge. -/
structure SmallState (d : ℕ) (S : Finset V) (G : Graph V) : Prop where
  valid : Valid d univ G
  separated : separated G S
  residual : ∀ x ∈ active d Sᶜ G, deg G x + 1 = d
  independent : ∀ x ∈ active d Sᶜ G, ∀ y ∈ active d Sᶜ G, ¬ G x y

/-- A complete isolated set with a saturated exterior. -/
def smallFinish (d : ℕ) (S : Finset V) (G : Graph V) : Prop :=
  separated G S ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G x y) ∧ ∀ x ∉ S, deg G x = d

def smallProb (k j : ℕ) : ℝ :=
  ∏ i ∈ range j, ((2*i+1:ℕ):ℝ) / ((2*i+1+2*k:ℕ):ℝ)

end LateClique
-- END SMALL COMPONENT DEFINITIONS
