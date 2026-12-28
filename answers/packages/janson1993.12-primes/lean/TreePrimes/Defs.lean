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
