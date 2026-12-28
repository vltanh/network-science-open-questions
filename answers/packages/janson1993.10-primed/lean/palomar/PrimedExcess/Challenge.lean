module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# The primed excess recurrence

The column index is j = 2r − d. The law uses the residual
of (7.26) multiplied by 108 / (m − 6), where m = 6r − 2d + 3.
The solution gives a single family of polynomials in r.
-/

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PrimedExcess

abbrev S := PowerSeries ℚ

def D (f : S) : S := X * derivative f

/-- Shift the deficiency index, with zeros outside the series. -/
def atShift (f : S) (d s : ℕ) := coeff d (X^s * f)

/-- The odd parameter m equals twice the kernel edge index plus three. -/
def orderParam (j d : ℕ) : ℚ := 3*(j:ℚ) + (d:ℚ) + 3

/-- The residual in the recurrence on the column with index j. -/
def step (m j a b c e f : ℚ) : ℚ :=
  3*(m-3)*a - 4*(m-2)*b - 27*j*(j-1)/(m-6)*c +
    36*j*(m-3)/(m-4)*e - 12*(m-2)*f

/-- The normalized recurrence in (7.26). Only even j+d is prescribed. -/
def law (F : ℕ → S) : Prop :=
  coeff 0 (F 0) = 1 ∧ ∀ j d : ℕ, Even (j+d) →
    step (orderParam j d) j (coeff d (F j)) (atShift (F (j+1)) d 1)
      (coeff d (F (j-2))) (atShift (F (j-1)) d 1) (atShift (F j) d 2) = 0

def K (V : S) : S := 3 - 12*X^2 - 4*X*V

def A (V J : S) : S := K V * J^2 + 12*X*J - 3

def B (V J : S) : S := K V * D J - 12*X*J^2 + (-36*X^2 + 4*X*V)*J + 12*X

/-- A unit series and its Euler derivative solve the quadratic relation. -/
def adapted (V J : S) : Prop :=
  coeff 0 V = 1 ∧ coeff 0 J = 1 ∧ D V = 3 * (J - V) ∧ A V J = 0

def col (V J : S) (j : ℕ) : S := V^j * J

/-- The differential expression before taking the coefficient of degree d. -/
def residual (V J : S) (j : ℕ) : S :=
  3*D (col V J j) + 9*(j:S)*col V J j -
  4*X*(D (col V J (j+1)) + (3*(j:S)+2)*col V J (j+1)) -
  9*(j:S)*V^(j-1) + 36*(j:S)*X*col V J (j-1) + 12*X*V^j -
  12*X^2*(D (col V J j) + (3*(j:S)+3)*col V J j)

/-- Newton polynomial in the column index. -/
def newton (V J : S) (d : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (d+1), Polynomial.C (coeff d ((V-1)^k * J) / (k.factorial:ℚ)) *
    descPochhammer ℚ k

def diagonal (V J : S) (d : ℕ) : Polynomial ℚ :=
  (newton V J d).comp (2 * Polynomial.X - (d:Polynomial ℚ))

end PrimedExcess
-- END SHARED DEFINITIONS

open PrimedExcess
open scoped Classical

namespace PrimedExcessChallenge

theorem scaling (r d m j a b c e f : ℚ) (hm : m = 6*r - 2*d + 3)
    (hj : j = 2*r-d) (hu : m ≠ 4) (hv : m ≠ 6) :
    step m j a b c e f = 108/(m-6) *
      ((r-d/3)*(r-1/2-d/3)*a -
       (r-d/2)*(r-1/2-d/2)*c -
       4/3*(r+1/6-d/3)*(r-1/2-d/3)*b +
       4*(r-d/2)*(r-1/2-d/3)*(r-d/3)/(r-1/6-d/3)*e -
       4*(r+1/6-d/3)*(r-1/2-d/3)*f) := by sorry

theorem unique (F G : ℕ → S) (hf : law F) (hg : law G)
    (j d : ℕ) (he : Even (j+d)) : coeff d (F j) = coeff d (G j) := by sorry

theorem construction : ∃ V J : S, adapted V J := by sorry

theorem initial (V J : S) (h : adapted V J) : coeff 1 V = -1 := by sorry

theorem compatibility (V J : S) (hd : D V = 3 * (J - V)) :
    2*(K V*J + 6*X)*B V J = K V * D (A V J) - 12*X*(J+4*X)*A V J := by sorry

theorem columns (V J : S) (h : adapted V J) (j : ℕ) :
    residual V J j = 0 := by sorry

theorem transfer (V J : S) (hd : D V = 3 * (J - V)) (j d s : ℕ) :
    (3*(j:ℚ)+d-s) * atShift (V^j) d s =
      3*(j:ℚ) * atShift (col V J (j-1)) d s := by sorry

theorem projection (V J : S) (hd : D V = 3 * (J - V)) (j d : ℕ)
    (he : Even (j+d)) :
    coeff d (residual V J j) =
      step (orderParam j d) j (coeff d (col V J j)) (atShift (col V J (j+1)) d 1)
        (coeff d (col V J (j-2))) (atShift (col V J (j-1)) d 1)
        (atShift (col V J j) d 2) := by sorry

theorem solves (V J : S) (h : adapted V J) : law (col V J) := by sorry

theorem values (V J : S) (h : coeff 0 V = 1) (j d : ℕ) :
    (newton V J d).eval (j:ℚ) = coeff d (col V J j) := by sorry

theorem top (V J : S) (h : adapted V J) (d : ℕ) :
    (newton V J d).natDegree = d ∧
    (newton V J d).leadingCoeff = (-1:ℚ)^d / (d.factorial:ℚ) := by sorry

theorem root (V J : S) (h : adapted V J) (d : ℕ) (hd : 0 < d) :
    (diagonal V J d).eval ((d:ℚ)/3-1/2) = 0 := by sorry

theorem formula (F : ℕ → S) (hf : law F) :
    ∃ V J : S, adapted V J ∧ ∀ d : ℕ,
      (diagonal V J d).natDegree = d ∧
      (diagonal V J d).leadingCoeff = (-2:ℚ)^d / (d.factorial:ℚ) ∧
      (0 < d → (diagonal V J d).eval ((d:ℚ)/3-1/2) = 0) ∧
      ∀ r : ℕ, d ≤ 2*r →
        (diagonal V J d).eval (r:ℚ) = coeff d (F (2*r-d)) := by sorry

end PrimedExcessChallenge
