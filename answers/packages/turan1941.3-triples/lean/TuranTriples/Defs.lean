module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace TuranTriples

open Finset

/-- A finite Turán system of density at most p. -/
def Bound (n k : ℕ) (p : ℚ) : Prop :=
  ∃ E : Finset (Finset (Fin n)),
    (∀ e ∈ E, #e = 3) ∧
    (∀ t : Finset (Fin n), #t = k → ∃ e ∈ E, e ⊆ t) ∧
    (#E : ℚ) ≤ p * n.choose 3

/-- Gain in the template with no mass in P. -/
def gain₅ : ℚ := 157285911 / 560000000000000000000

/-- Gain conditional on the triple lying in V in the capacity-five construction. -/
def gain₆ : ℚ := 32358282211 / 768000000000000000000000

/-- Equation (3) of Ma and Zhao with the displayed weights and adjustment. -/
noncomputable def maZhao (ε : ℝ) : ℝ :=
  162 * ε ^ 3 - 3 * (152 * (389 / 2)) ^ 2 * ε ^ 4 / (1/2 - 316 * ε)

/-- The bound for a disjoint union with a blocks of capacity four and b of capacity five. -/
def ratio (m a b : ℕ) : ℚ :=
  (4 * (m : ℚ) - 64 * a * gain₅ - 8 * b * gain₆) / (m : ℚ) ^ 3

/-- A saving s/2 from the unrounded Goodman bound on monochromatic triples.
Here n = 2t + e with e equal to zero or one. -/
def Bonus (t e : ℕ) (s : ℤ) : Prop :=
  ∃ E : Finset (Finset (Fin (2*t+e))),
    (∀ f ∈ E, #f = 3) ∧
    (∀ U : Finset (Fin (2*t+e)), #U = 5 → ∃ f ∈ E, f ⊆ U) ∧
    6 * (#E : ℤ) + 3 * s ≤
      (2*(t : ℤ)+e) * ((2*(t : ℤ)+e)^2 + 2 - 3*((t : ℤ)+1)*(t+e))

end TuranTriples
