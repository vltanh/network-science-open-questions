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
