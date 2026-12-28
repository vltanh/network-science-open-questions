module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ExcessSolver

abbrev S := PowerSeries ℚ

abbrev P := MvPolynomial (Fin 3) ℚ

def z : P := MvPolynomial.X 0

def v : P := MvPolynomial.X 1

def w : P := MvPolynomial.X 2

def part (i : Fin 3) (p : P) : P := MvPolynomial.pderiv i p

def D (f : S) : S := X * derivative f

/-- Substitute the series variable, a unit series and its Euler derivative. -/
def sub (f : S) : P →+* S :=
  MvPolynomial.eval₂Hom C (fun i => if i = 0 then X else if i = 1 then f else D f)

def origin : P →+* ℚ := MvPolynomial.eval (fun i => if i = (1:Fin 3) then 1 else 0)

def pivot (A : P) (n : ℕ) : ℚ := origin (part 1 A) + (n:ℚ)*origin (part 2 A)

def regular (A : P) : Prop :=
  origin A = 0 ∧ origin (part 2 A) ≠ 0 ∧ origin (part 0 A) ≠ 0 ∧
    ∀ n : ℕ, 0 < n → pivot A n ≠ 0

def H (A : P) := v * part 2 A

def T (A p : P) : P :=
  H A * (z * part 0 p + w * part 1 p) -
  v * (z * part 0 A + w * part 1 A) * part 2 p

/-- Numerator of the k-th Euler derivative for shift s and column n. -/
def jet (A G : P) (n s : ℕ) : ℕ → P
  | 0 => G
  | k+1 =>
    let q := jet A G n s k
    H A * T A q +
      (H A * ((s:P) * H A + (n:P)*w*part 2 A) - 2*(k:P) * T A (H A)) * q

/-- One monomial in the coefficient recurrence, specialized to a column. -/
structure Term where
  scalar : ℚ
  shift : ℕ
  column : ℕ
  order : ℕ

def numerator (A G : P) (h : ℕ) (t : Term) : P :=
  MvPolynomial.C t.scalar * z^t.shift * v^t.column * H A^(2*(h-t.order)) *
    jet A G t.column t.shift t.order

def entry (f g : S) (d : ℕ) (t : Term) : ℚ :=
  t.scalar * (d:ℚ)^t.order * coeff d (X^t.shift * f^t.column * g)

def newton (f g : S) (d : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (d+1), Polynomial.C (coeff d ((f-1)^k * g) / (k.factorial:ℚ)) *
    descPochhammer ℚ k

def ordinary : P := w - 4*z*v + 3*v - 3

def primed : P := (3-12*z^2-4*z*v)*(3*v+w)^2 + 36*z*(3*v+w) - 27

end ExcessSolver
-- END SHARED DEFINITIONS
