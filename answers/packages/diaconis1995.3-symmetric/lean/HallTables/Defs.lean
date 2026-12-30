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
