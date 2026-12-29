module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
open PowerSeries
noncomputable section

namespace EdgeLift

/-- Exponential series of allowed incident sets. -/
def block : ℝ⟦X⟧ := mk fun n => if n < 3 then 0 else 1 / (n.factorial : ℝ)

/-- Labelled slots put into v unordered blocks of size at least three. -/
def slots (v n : ℕ) : ℝ :=
  n.factorial * coeff n (block ^ v) / (v.factorial : ℝ)

/-- The normalized function F(X/4) of the kernel formula. -/
def basis : ℝ⟦X⟧ := mk fun n => 6 / ((n+3).factorial : ℝ)

/-- Value of the deficiency polynomial at (v+d)/2. -/
def polyVal (v d : ℕ) : ℝ := 4 ^ d * coeff d (basis ^ v)

/-- Gamma denominator for the monomial of degree n/2. -/
def weight (n : ℕ) : ℝ := Real.Gamma (n / 2 + 1 : ℝ)

/-- Coefficients in powers of the square root of x, with x half the edge weight. -/
def lift (v n : ℕ) : ℝ := slots v n / weight n

/-- Caputo half derivative on coefficients of nonnegative half powers. -/
def half (f : ℕ → ℝ) (n : ℕ) : ℝ := weight (n+1) / weight n * f (n+1)

/-- The x(2xD+1) term on half powers. -/
def raiseTerm (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < 2 then 0 else (n - 1 : ℝ) * f (n-2)

/-- Weight of an open kernel with h named ends and m internal edges. -/
def opened (v m h : ℕ) : ℝ := slots v (2*m+h) / (2^m * (m.factorial : ℝ))

end EdgeLift

open scoped PowerSeries
open EdgeLift
open scoped Classical

namespace EdgeLiftChallenge

theorem insertSlot (v n : ℕ) :
    slots (v+1) (n+1) = (v+1 : ℝ) * slots (v+1) n +
      n * (n - 1 : ℝ) / 2 * slots v (n-2) := by sorry

theorem normalize (v d : ℕ) :
    slots v (3*v+d) =
      ((3*v+d).factorial : ℝ) * polyVal v d / (6^v * 4^d * (v.factorial : ℝ)) := by sorry

theorem halfStep (v d : ℕ) :
    (3 * (v+1) + (d+1) : ℝ) * polyVal (v+1) (d+1) =
      (v+1 : ℝ) * (3 * polyVal v (d+1) + 4 * polyVal (v+1) d) := by sorry

theorem shifted (v h n : ℕ) :
    (half^[h] (lift v)) n = slots v (n+h) / weight n := by sorry

theorem equation (v n : ℕ) :
    half (lift (v+1)) n = (v+1 : ℝ) * lift (v+1) n + raiseTerm (lift v) n := by sorry

theorem uniqueLift (f : ℕ → ℕ → ℝ) (h0 : f 0 = lift 0)
    (hc : ∀ v, f (v+1) 0 = 0)
    (he : ∀ v n, half (f (v+1)) n = (v+1 : ℝ) * f (v+1) n + raiseTerm (f v) n) :
    f = lift := by sorry

theorem square (v n : ℕ) :
    lift v 1 = 0 ∧ half (half (lift v)) n = (n / 2 + 1 : ℝ) * lift v (n+2) := by sorry

theorem exposed (v m h : ℕ) :
    (half^[h] (lift v)) (2*m) / 2^m = opened v m h := by sorry

theorem endpoint (v m h : ℕ) :
    opened (v+1) m (h+1) = (v+1 : ℝ) * opened (v+1) m h +
      (if m = 0 then 0 else (m + h - 1/2 : ℝ) * opened v (m-1) h) +
      h * (h - 1 : ℝ) / 2 * opened v m (h-2) := by sorry

theorem splice (v m h : ℕ) :
    opened v m (h+2) = 2 * (m+1 : ℝ) * opened v (m+1) h := by sorry

end EdgeLiftChallenge
