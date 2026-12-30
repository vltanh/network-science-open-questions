module

public import SparseColours.FixedCliqueDefs

/-! Closed form of the leading coefficient when the extremisers are unions of cliques. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

/-- Partitions of the entire vertex set into u blocks of size b. -/
def blocks (V : Type) [Fintype V] (b u : ℕ) : Finset (Finset (Finset V)) :=
  univ.filter fun F => F.card = u ∧ F.biUnion id = univ ∧
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧ ∀ A ∈ F, A.card = b

variable {V : Type} [Fintype V] {t : ℕ}

/-- The union of the edge sets of the complete graphs on the blocks. -/
def blockEdges (F : Finset (Finset V)) := F.biUnion (fun S => S.powersetCard 2)

/-- The unoriented edge set of a simple word. -/
def keys (ω : Fresh V t) :=
  univ.image fun i => ({(ω.val i).val.1,(ω.val i).val.2} : Finset V)

/-- The leading polynomial at a fixed budget for three colours, and
at zero budget for every fixed palette. -/
def CliqueCoefficient : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ u : ℕ, 1 ≤ u → (q = 3 ∨ u = 1) → ∀ d : ℝ,
    coefficient q u (leastExcess q u) d =
      ((((2:ℕ):ℝ)*d)^(q+1).choose 2 / (q+1).factorial)^u / u.factorial

end SparseColours.Fixed
