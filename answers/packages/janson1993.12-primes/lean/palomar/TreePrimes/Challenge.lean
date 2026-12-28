module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Arithmetic of the tree-component expansion

The formal coefficient is the sum of the integrated Taylor terms.
The analytic remainder and prime number theorem estimates belong
to the accompanying manuscript.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TreePrimes

/-- Product of the first k positive odd numbers, including the empty product. -/
def odds (k : ℕ) := Nat.doubleFactorial (2*k-1)

/-- Normalized half-integral gamma moment. -/
def moment (k : ℕ) : ℚ := (odds k:ℚ) / 2^k

/-- Term from Taylor expansion with j cubic factors, before simplification. -/
def integrated (n j : ℕ) : ℚ :=
  moment (2*n-j-1) * 2^(n-2*j) * (-4/3)^j /
  (2 * ((n-2*j).factorial:ℚ) * (j.factorial:ℚ))

def term (n j : ℕ) : ℚ :=
  (-2/3)^j * (odds (2*n-j-1):ℚ) /
  (2^n * ((n-2*j).factorial:ℚ) * (j.factorial:ℚ))

def coeff (n : ℕ) := ∑ j ∈ range (n/2+1), term n j

/-- Ratio from index j to j+1 for the terminating Gauss polynomial at 4/3. -/
def ratio (n j : ℕ) : ℚ :=
  (-(n:ℚ)/2+j) * ((1-(n:ℚ))/2+j) * (4/3) /
  ((3/2-2*(n:ℚ)+j) * ((j:ℚ)+1))

def gauss (n : ℕ) := ∑ j ∈ range (n/2+1), ∏ i ∈ range j, ratio n i

/-- Guaranteed contribution of a prime power q to the numerator. -/
def level (n q : ℕ) := n/q + if q+2 ≤ 3*(n%q) then 1 else 0

def bound (n p : ℕ) :=
  ∑ i ∈ Ico 1 (Nat.log p (4*n)+1), level n (p^i)

end TreePrimes
-- END SHARED DEFINITIONS

open TreePrimes
open scoped Classical

namespace TreePrimesChallenge

theorem expansion (n : ℕ) (hn : 0 < n) :
    ∑ j ∈ range (n/2+1), integrated n j = coeff n := by sorry

theorem adjacent (n j : ℕ) (hj : j < n/2) :
    term n (j+1) = term n j * ratio n j := by sorry

theorem formula (n : ℕ) :
    coeff n = (odds (2*n-1):ℚ) / (2^n * (n.factorial:ℚ)) * gauss n := by sorry

theorem two (n : ℕ) :
    coeff n ≠ 0 ∧ padicValRat 2 (coeff n) =
      -((n + multiplicity 2 n.factorial : ℕ) : ℤ) := by sorry

theorem tripling (k : ℕ) :
    multiplicity 3 (odds (3*k)) = k + multiplicity 3 (odds k) := by sorry

theorem three (n : ℕ) (hn : 0 < n) :
    padicValRat 3 (coeff n) = multiplicity 3 ((2*(n/2)).choose (n/2)) := by sorry

theorem quotient (n j q : ℕ) (hn : 0 < n) (hj : j ≤ n/2) (hq : 5 ≤ q) :
    level n q + (2*n-j-1)/q + (n-2*j)/q + j/q ≤ (2*(2*n-j-1))/q := by sorry

theorem valuation (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (h : 5 ≤ p) :
    (bound n p:ℤ) ≤ padicValRat p (coeff n) := by sorry

theorem denominator (n : ℕ) (hn : 0 < n) :
    (coeff n).den = 2^(n + multiplicity 2 n.factorial) := by sorry

theorem coverage (n p : ℕ) (hp : p.Prime) (h : 5 ≤ p) (hpn : p+2 ≤ 3*n) :
    (p:ℤ) ∣ (coeff n).num := by sorry

theorem interval (n q : ℕ) (hq : 5 ≤ q) :
    level n q = (2*n)/q - n/q +
      if q+2 ≤ 3*(n%q) ∧ 2*(n%q) < q then 1 else 0 := by sorry

theorem window (n q k : ℕ) (hq : 5 ≤ q) :
    ((2*k+1)*q > 2*n ∧ (3*k+1)*q + 2 ≤ 3*n) ↔
    k = n/q ∧ q+2 ≤ 3*(n%q) ∧ 2*(n%q) < q := by sorry

theorem sharp (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (h : 5 ≤ p) :
    ∃ j ≤ n/2, padicValRat p (term n j) = (bound n p:ℤ) ∧
      ∀ k ≤ n/2, padicValRat p (term n j) ≤ padicValRat p (term n k) := by sorry

end TreePrimesChallenge
