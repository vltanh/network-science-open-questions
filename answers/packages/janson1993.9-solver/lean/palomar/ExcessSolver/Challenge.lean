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

/-!
# Differential certificates for recurrence solutions

The variables of the polynomial ring represent z, V and its
Euler derivative. A certificate is a divisibility identity
whose specialization gives a coefficient recurrence.
-/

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

open ExcessSolver
open scoped Classical

namespace ExcessSolverChallenge

theorem response (p : P) (f g : S) (n : ℕ) (hn : 0 < n)
    (hf : coeff 0 f = 1) (hg : coeff 0 g = 1)
    (he : ∀ i < n, coeff i f = coeff i g) :
    coeff n (sub f p) - coeff n (sub g p) =
      pivot p n * (coeff n f - coeff n g) := by sorry

theorem construction (A : P) (ha : regular A) :
    ∃! f : S, coeff 0 f = 1 ∧ sub f A = 0 := by sorry

theorem slope (A : P) (f : S) (hf : coeff 0 f = 1) (he : sub f A = 0) :
    pivot A 1 * coeff 1 f = -origin (part 0 A) := by sorry

theorem instances : regular ordinary ∧ regular primed ∧
    -origin (part 0 ordinary) / pivot ordinary 1 = 1 ∧
    -origin (part 0 primed) / pivot primed 1 = -1 := by sorry

theorem chain (p : P) (f : S) :
    D (sub f p) = X * sub f (part 0 p) + D f * sub f (part 1 p) +
      D (D f) * sub f (part 2 p) := by sorry

theorem elimination (A p : P) (f : S) (he : sub f A = 0) :
    sub f (T A p) = sub f (H A) * D (sub f p) := by sorry

theorem jets (A G : P) (f : S) (he : sub f A = 0) (n s k : ℕ) :
    (sub f (H A))^(2*k) * D^[k] (X^s * f^n * sub f G) =
      X^s * f^n * sub f (jet A G n s k) := by sorry

theorem certificate {ι : Type} (I : Finset ι) (t : ι → Term)
    (A G : P) (f : S) (l h d : ℕ)
    (hf : coeff 0 f = 1) (he : sub f A = 0) (hw : origin (part 2 A) ≠ 0)
    (ho : ∀ i ∈ I, (t i).order ≤ h)
    (hc : A ∣ v^l * ∑ i ∈ I, numerator A G h (t i)) :
    ∑ i ∈ I, entry f (sub f G) d (t i) = 0 := by sorry

theorem values (f g : S) (hf : coeff 0 f = 1) (n d : ℕ) :
    (newton f g d).eval (n:ℚ) = coeff d (f^n*g) := by sorry

theorem top (f g : S) (hf : coeff 0 f = 1) (hg : coeff 0 g = 1)
    (hl : coeff 1 f ≠ 0) (d : ℕ) :
    (newton f g d).natDegree = d ∧
    (newton f g d).leadingCoeff = (coeff 1 f)^d/(d.factorial:ℚ) := by sorry

theorem sound (A G : P) (ha : regular A) (hg : origin G = 1) :
    ∃ f : S, coeff 0 f = 1 ∧ sub f A = 0 ∧
      (∀ d : ℕ, (newton f (sub f G) d).natDegree = d ∧
        (newton f (sub f G) d).leadingCoeff =
          (-origin (part 0 A)/pivot A 1)^d/(d.factorial:ℚ) ∧
        ∀ n : ℕ, (newton f (sub f G) d).eval (n:ℚ) = coeff d (f^n * sub f G)) ∧
      ∀ {ι : Type} (I : Finset ι) (t : ι → Term) (l h d : ℕ),
        (∀ i ∈ I, (t i).order ≤ h) →
        (A ∣ v^l * ∑ i ∈ I, numerator A G h (t i)) →
        ∑ i ∈ I, entry f (sub f G) d (t i) = 0 := by sorry

end ExcessSolverChallenge
