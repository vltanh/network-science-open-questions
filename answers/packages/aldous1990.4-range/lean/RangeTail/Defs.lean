module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace RangeTail

variable {V : Type}

def Z (p : ℕ → ℝ) (t : ℕ) : ℝ := ∏ i ∈ range t, (1 - p i)

def H (p : ℕ → ℝ) (η : ℝ) (t : ℕ) : ℝ :=
  if η < Z p t then 1 / Z p (t+1) else 0

def weight (p : ℕ → ℝ) (a : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ range m, (1 - a * p i)

/-- The discovery increment at index i refers to observation i+1. -/
def deviation (p B Y : ℕ → ℝ) (η : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, H p η i * (Y i - p i * B i)

def loss (p U B Y : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, (U i - U (i+1) - Y i + p i * (B i - U i))

def test (p : V → ℕ → ℝ) (b : ℝ) (s : Finset ℕ) (v : V) : ℝ :=
  ∏ i ∈ s, (1 - p v i / b)

def score [Fintype V] (M w : V → ℝ) : ℝ := ∑ v, w v * M v

def mixed (a : ℝ) (f : ℕ → V → ℝ) (s : Finset ℕ) (v : V) : ℝ :=
  ∏ i ∈ s, (1 - a + a * f i v)

/-- Exponential lower envelope for the total product weight. -/
def profile (N m : ℕ) (a b : ℝ) : ℝ :=
  N * Real.exp (-(a / (1 - a * b)) * m / N)

end RangeTail
-- END SHARED DEFINITIONS
