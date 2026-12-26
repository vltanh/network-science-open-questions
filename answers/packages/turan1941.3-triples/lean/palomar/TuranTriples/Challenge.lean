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

open Finset TuranTriples

namespace TuranTriplesChallenge

/-- Comparison over the whole positive-weight parameter range in equation (3). -/
theorem comparison {ε : ℝ} (h : 0 ≤ ε) (he : 316 * ε < 1 / 2) :
    maZhao ε < 504 / (10 : ℝ) ^ 24 ∧
    500000000 * maZhao ε < gain₅ ∧ 80000000 * maZhao ε < gain₆ := by sorry

/-- The system on all n vertices covering the five-sets. -/
theorem five (n : ℕ) : Bound n 5 (1/4 - gain₅) := by sorry

/-- The system on all n vertices covering the six-sets. -/
theorem six (n : ℕ) : Bound n 6 (4/25 - (2/5)^3 * gain₆) := by sorry

/-- Disjoint blocks of capacities two, three, four and five. -/
theorem blocks (n a b c d : ℕ) (h : 0 < 4*a + 5*b + 2*c + 3*d) :
    Bound n (4*a + 5*b + 2*c + 3*d + 1) (ratio (4*a + 5*b + 2*c + 3*d) a b) := by sorry

/-- A uniform saving in the numerator at every capacity at least four. -/
theorem uniform (n m : ℕ) (hm : 4 ≤ m) :
    Bound n (m+1) ((4 - 8 * gain₆ / 5) / (m : ℚ)^2) := by sorry

/-- Finite refinement at even orders. -/
theorem even_bonus (t : ℕ) (ht : 2105000 ≤ t) :
    Bonus t 0 (let b : ℤ := (t / 2105000 : ℕ)
               b^2 * (4190554*b - 4187996)) := by sorry

/-- Finite refinement on the initial interval of odd orders. -/
theorem odd_interval (t : ℕ) (ht : 2500000 ≤ t) (hu : t < 3500000) :
    Bonus t 1 ((t : ℤ) - 2490950) := by sorry

/-- Finite refinement on the remaining odd orders. -/
theorem odd_bonus (t : ℕ) (ht : 3500000 ≤ t) :
    Bonus t 1 (1528808 * ((t / 3500000 : ℕ) : ℤ)^3) := by sorry

end TuranTriplesChallenge
