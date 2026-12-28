module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PriceSample

/-- Index zero means one success. The common multiplier is arbitrary. -/
def Profile (c : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 0 < x i ∧ (i + 1 + c) * x (i+1) = (i + 1) * x i

/-- Hold only the cells for one through M successes. -/
def cut (M : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < M then x i else 0

/-- Weight of i failures among s+i independently sampled items, omitting the common power of p. -/
def weight (q : ℝ) (s i : ℕ) : ℝ :=
  ((s+i).choose i : ℝ) * q^i

/-- The Taylor coefficient divided by the corresponding power of the retention rate. -/
def raw (d : ℕ) (p : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑' i, weight (1-p) (j+d) i * x (j+i)

/-- The expected cell frequency with one publication protected when d = 0,
and with positive observed counts only when d = 1. -/
def sample (d : ℕ) (p : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  p^(j+d) * raw d p x j

/-- Second beta argument inferred by matching the ratio of successive cells. -/
def fit (y : ℕ → ℝ) (j : ℕ) : ℝ :=
  (j+1 : ℝ) * (y j / y (j+1) - 1)

/-- Coefficients of the discrepancy from a proposed parameter b before Taylor expansion. -/
def errorTerm (d : ℕ) (p b : ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k + 1 : ℝ) * x k - (k + 1 + p*b + (1-p)*(k+2+d)) * x (k+1) +
    (1-p)*(k+2+d) * x (k+2)

/-- Rising product divided by the factorial. -/
def rise (a : ℝ) : ℕ → ℝ :=
  Nat.rec 1 (fun k v => (a+k)*v/(k+1))

/-- The k-th forward difference using the convention x(j) minus x(j+1). -/
def level (x : ℕ → ℝ) : ℕ → ℕ → ℝ :=
  Nat.rec x (fun _ f j => f j - f (j+1))

/-- Multiplication of formal series in the deletion probability. -/
def product (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.antidiagonal n, f i.1 * g i.2

end PriceSample
-- END SHARED DEFINITIONS
