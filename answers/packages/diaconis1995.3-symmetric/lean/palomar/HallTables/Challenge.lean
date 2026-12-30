module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace HallTables

abbrev Point (q : ℕ) := Fin q → ℕ

variable {q : ℕ}

def mass (x : Point q) := ∑ j, x j

def trim (x : Point q) (j : Fin q) (k : ℕ) : Point q :=
  Function.update x j (x j - k)

def Newton (H : ℕ → Point q → ℚ) : Prop :=
  (∀ x, H 0 x = if mass x = 0 then 1 else 0) ∧
  ∀ (r : ℕ) x, (r + 1 : ℚ) * H (r+1) x = ∑ j, ∑ k ∈ range (x j),
    if k ≤ r then H (r-k) (trim x j (k+1)) else 0

def halfLine (i j : Fin q) (a b : ℕ) : Prop := if j < i then b < a else a ≤ b

def aligned (i : Fin q) (S : Finset (Fin q)) (x y : Point q) : Prop :=
  ∀ j, j ≠ i → if j ∈ S then halfLine i j (x j) (y j) else x j = y j

def stage (A : Finset (Point q)) (f : Point q → ℚ)
    (i : Fin q) (S : Finset (Fin q)) (y : Point q) : ℚ :=
  ∑ x ∈ A, if aligned i S x y then f x else 0

open Polynomial

def sheet (a d : ℕ) : Polynomial (Polynomial ℤ) :=
  C ((1+X)^a) * (X+C (1+3*X))^d

def line (a h : ℕ) : Polynomial ℤ := (1+X)^a * (1+3*X)^h

def term (a h b : ℕ) : ℤ := (line a h).coeff b

def foldPairs (n : ℕ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | b+1 => ((n - 2*b : ℕ) : ℤ) * ((n - 2*b - 1 : ℕ) : ℤ) * foldPairs n f b
              + 2^(b+1) * (b+1).factorial * f (b+1)

end HallTables
-- END SHARED DEFINITIONS

open HallTables
open scoped Classical BigOperators

namespace HallTablesChallenge

theorem newton {q : ℕ} (H : ℕ → Point q → ℚ) (recurrence : Newton H)
    (r : ℕ) (x : Point q) :
    H r x = if mass x = r then 1 else 0 := by sorry

theorem pivot {q : ℕ} [NeZero q] (x y : Point q) (deg : mass x ≤ mass y) :
    (∑ i : Fin q, if aligned i univ x y then (-1:ℚ)^i.val else 0) =
      if x ≤ y then 1 else 0 := by sorry

theorem inject {q : ℕ} (x y : Point q) (i : Fin q) (deg : mass x = mass y)
    (eq : ∀ j, j ≠ i → x j = y j) : x = y := by sorry

theorem sweep {q : ℕ} (A : Finset (Point q)) (f : Point q → ℚ)
    (i j : Fin q) (S : Finset (Fin q)) (y : Point q)
    (bound : ℕ) (cap : ∀ x ∈ A, x j ≤ bound) (ne : j ≠ i) (fresh : j ∉ S) :
    stage A f i (insert j S) y =
      ∑ a ∈ range (bound+1), if halfLine i j a (y j)
        then stage A f i S (Function.update y j a) else 0 := by sorry

theorem transfer {q : ℕ} [NeZero q] (H : ℕ → Point q → ℚ) (recurrence : Newton H)
    (A : Finset (Point q)) (f : Point q → ℚ) (y : Point q) (r : ℕ)
    (deg : ∀ x ∈ A, mass y = mass x + r) :
    (∑ i : Fin q, (-1:ℚ)^i.val * stage A f i univ y) =
      ∑ x ∈ A, if x ≤ y then f x * H r (y - x) else 0 := by sorry

theorem profile (a d b j : ℕ) :
    2^j * ((sheet a d).coeff j).coeff b =
      2^j * (d.choose j : ℤ) * term a (d-j) b := by sorry

theorem differential (a h : ℕ) :
    (1 + 4 * Polynomial.X + 3 * Polynomial.X^2) * Polynomial.derivative (line a h) =
      (Polynomial.C ((a:ℤ)+3*h) + Polynomial.C (3*((a:ℤ)+h))*Polynomial.X) * line a h := by sorry

theorem coefficients (a h : ℕ) :
    term a h 0 = 1 ∧ term a h 1 = (a:ℤ) + 3*h ∧
    ∀ b : ℕ, (b+2:ℤ) * term a h (b+2) =
      ((a:ℤ) + 3*h - 4*(b+1)) * term a h (b+1) +
      3 * ((a:ℤ)+h-b) * term a h b := by sorry

theorem stream (n : ℕ) (f : ℕ → ℤ) (b : ℕ) (bound : 2*b ≤ n) :
    ((n-2*b).factorial : ℤ) * foldPairs n f b =
      ∑ t ∈ range (b+1), ((n-2*t).factorial : ℤ) * 2^t * t.factorial * f t := by sorry

end HallTablesChallenge
