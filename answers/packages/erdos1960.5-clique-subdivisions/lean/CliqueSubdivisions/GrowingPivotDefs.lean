module

public import CliqueSubdivisions.PivotWindow

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Forest

variable {n : ℕ}

/-- A witness of failure in the class with prescribed demand. -/
def missing (D B b : ℕ) (S : EdgeSet n) :=
  ∃ R : ℕ, R ≤ B ∧ ∃ H : SimpleGraph (Fin R), (∀ i, 2 ≤ deg H i) ∧
    (∀ i, deg H i ≤ D) ∧ demand H D = b ∧ ¬ occurs H S

def failure (D B b k : ℕ) (L : ℝ) (m : Fin (n.choose 2)) (π : Ordering n) :=
  atStep (hubs D b) π m ∧ Pivot.good D B k L (through π m) ∧ missing D B b (through π m)

/-- Coverage of all positive demands up to the order cutoff. -/
def coveredAll (D B k : ℕ) (a c C : ℝ) (π : Ordering n) :=
  ∀ b : ℕ, 0 < b → b ≤ B →
    Pivot.covered D B b k (C * factorD D n) (steps n D a c) π

/-- Simultaneous equality of the first steps at a fixed maximum degree. -/
def successAll (D B : ℕ) (π : Ordering n) :=
  ∀ R : ℕ, R ≤ B → ∀ H : SimpleGraph (Fin R), (∀ i, 2 ≤ deg H i) →
    (∀ i, deg H i ≤ D) → 0 < demand H D → Pivot.success H D π

end

end CliqueSubdivisions.GrowingPivot
