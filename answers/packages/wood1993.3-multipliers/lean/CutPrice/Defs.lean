module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CutPrice

variable {E : Type}

def spend (c : E → ℕ) (A : Finset E) : ℕ := ∑ e ∈ A, c e

def cap (c : E → ℕ) (x : ℚ) (e : E) := min 1 (x * c e)

def score (c : E → ℕ) (R : ℕ) (x : ℚ) (C : Finset E) : ℚ :=
  (∑ e ∈ C, cap c x e) - x * R

def threshold (d : ℕ) : ℚ := 1 / (d : ℚ)

variable [DecidableEq E]

/-- L is the affordable prefix. The next cost d is attained in C minus L. -/
structure Split (c : E → ℕ) (R : ℕ) (C L : Finset E) (d : ℕ) : Prop where
  subset : L ⊆ C
  positive : 0 < d
  low : ∀ i ∈ L, c i ≤ d
  high : ∀ i ∈ C \ L, d ≤ c i
  nextCost : ∃ i ∈ C \ L, c i = d
  feasible : spend c L ≤ R
  full : R < spend c L + d

/-- Every affordable deletion from this cut leaves at least K items. -/
def Survives (c : E → ℕ) (R : ℕ) (C : Finset E) (K : ℕ) : Prop :=
  ∀ A ⊆ C, spend c A ≤ R → K ≤ (C \ A).card

/-- The clipped sum on each cut, before integer rounding. -/
def Certifies (c : E → ℕ) (R : ℕ) (D : Finset (Finset E)) (x b : ℚ) : Prop :=
  ∀ C ∈ D, b ≤ score c R x C

def price (K R u : ℕ) : ℚ := (K : ℚ) / ((K : ℚ) + R - u)

def guarantee (K R u : ℕ) : ℚ := price K R u * K

end CutPrice
-- END SHARED DEFINITIONS
