module

public import TuranTriples.Finite

public section

open Finset TuranTriples

namespace TuranTriplesChallenge

/-- Comparison over the whole positive-weight parameter range in equation (3). -/
theorem comparison {ε : ℝ} (h : 0 ≤ ε) (he : 316 * ε < 1 / 2) :
    maZhao ε < 504 / (10 : ℝ) ^ 24 ∧
    500000000 * maZhao ε < gain₅ ∧ 80000000 * maZhao ε < gain₆ := by
  exact TuranTriples.comparison h he

/-- The system on all n vertices covering the five-sets. -/
theorem five (n : ℕ) : Bound n 5 (1/4 - gain₅) := by
  exact TuranTriples.five n

/-- The system on all n vertices covering the six-sets. -/
theorem six (n : ℕ) : Bound n 6 (4/25 - (2/5)^3 * gain₆) := by
  exact TuranTriples.six n

/-- Disjoint blocks of capacities two, three, four and five. -/
theorem blocks (n a b c d : ℕ) (h : 0 < 4*a + 5*b + 2*c + 3*d) :
    Bound n (4*a + 5*b + 2*c + 3*d + 1) (ratio (4*a + 5*b + 2*c + 3*d) a b) := by
  exact TuranTriples.blocks n a b c d h

/-- A uniform saving in the numerator at every capacity at least four. -/
theorem uniform (n m : ℕ) (hm : 4 ≤ m) :
    Bound n (m+1) ((4 - 8 * gain₆ / 5) / (m : ℚ)^2) := by
  exact TuranTriples.uniform n m hm

/-- Finite refinement at even orders. -/
theorem even_bonus (t : ℕ) (ht : 2105000 ≤ t) :
    Bonus t 0 (let b : ℤ := (t / 2105000 : ℕ)
               b^2 * (4190554*b - 4187996)) := by
  exact TuranTriples.even_bonus t ht

/-- Finite refinement on the initial interval of odd orders. -/
theorem odd_interval (t : ℕ) (ht : 2500000 ≤ t) (hu : t < 3500000) :
    Bonus t 1 ((t : ℤ) - 2490950) := by
  exact TuranTriples.odd_interval t ht hu

/-- Finite refinement on the remaining odd orders. -/
theorem odd_bonus (t : ℕ) (ht : 3500000 ≤ t) :
    Bonus t 1 (1528808 * ((t / 3500000 : ℕ) : ℤ)^3) := by
  exact TuranTriples.odd_bonus t ht

end TuranTriplesChallenge
