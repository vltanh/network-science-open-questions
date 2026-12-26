module

public import SphereContributions.KernelDefs

/-! Ordered conflict graphs and a finite version of the geometric color law. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

/-- The neighbors in D i precede i. -/
def earlier {Y : Type} [LinearOrder Y] (D : Y → Finset Y) : Prop :=
  ∀ i, ∀ j ∈ D i, j < i

/-- No conflict at any of the vertices in S. -/
def proper {Y A : Type} [DecidableEq A] (D : Y → Finset Y) (S : Finset Y) (c : Y → A) :
    Prop := ∀ i ∈ S, c i ∉ (D i).image c

/-- Probability of passing the selected tests under independent colors of masses w. -/
def colourMass {Y A : Type} [Fintype Y] [Fintype A] [DecidableEq Y] [DecidableEq A]
    (w : A → ℝ) (D : Y → Finset Y) (S : Finset Y) : ℝ :=
  ∑ c : Y → A, (∏ i, w (c i)) * (if proper D S c then 1 else 0)

/-- Geometric masses on k colors with the tail shared equally among m others. -/
def palette (k m : ℕ) (q : ℝ) (i : Fin (k+m)) : ℝ :=
  if i.val < k then (1-q)*q^i.val else q^k / m

end

end SphereContributions
