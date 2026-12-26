module

public import SphereContributions.Defs

/-! Labelled edges of loopless multigraphs and the first Symanzik polynomial. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {I X : Type} [DecidableEq I] [DecidableEq X]

/-- Each edge label records its unordered pair of endpoints. -/
def goodKernel (b : I → Finset X) (E : Finset I) : Prop :=
  (∀ e ∈ E, #(b e) = 2) ∧
  (∀ v, #(E.filter fun e => v ∈ b e) ≤ 3) ∧
  ∀ p, #(E.filter fun e => b e = p) ≤ 2

/-- A forest, by the edge count on every nonempty subgraph. -/
def forest (b : I → Finset X) (A : Finset I) : Prop :=
  ∀ F ⊆ A, F.Nonempty → #F < #(F.biUnion b)

/-- Maximal forests, which are the spanning trees in a connected graph. -/
def maximalForests (b : I → Finset X) (E : Finset I) : Finset (Finset I) :=
  E.powerset.filter fun A => forest b A ∧ ∀ B ⊆ E, A ⊆ B → forest b B → A = B

/-- Generating polynomial of complements of maximal forests. -/
def symanzik (b : I → Finset X) (E : Finset I) (t : I → ℝ) : ℝ :=
  ∑ T ∈ maximalForests b E, ∏ i ∈ E \ T, t i

/-- Positive parameters for the massive integral. -/
def octant (I : Type) : Set (I → ℝ) :=
  Set.univ.pi fun _ => Set.Ioi 0

/-- Schwinger density for the three-dimensional massive integral. -/
def density [Fintype I] (b : I → Finset X) (t : I → ℝ) : ℝ :=
  Real.exp (-(∑ i, t i)) * (symanzik b univ t)^(-(3/2:ℝ))

end

end SphereContributions
