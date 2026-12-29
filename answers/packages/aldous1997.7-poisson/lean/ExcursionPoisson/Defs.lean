module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ExcursionPoisson

def weight (r s : ℝ) := r^2*s/2 + r*s^2/2 + s^3/6

def rate (r s : ℝ) := r*s + s^2/2

def mass (x : ℕ → ℝ) (u : Finset ℕ) := ∑ i ∈ u, x i

def lift (h : Finset ℕ → ℝ) (s : Finset ℕ) := ∑ u ∈ s.powerset, h u

def dropAt (f : Finset ℕ → ℝ) (i : ℕ) (s : Finset ℕ) :=
  f s - f (s.erase i)

def linear (s : Finset ℕ) (x : ℕ → ℝ) (f : Finset ℕ → ℝ) :=
  ∑ i ∈ s, x i * dropAt f i s

def quadratic (s : Finset ℕ) (x : ℕ → ℝ) (f : Finset ℕ → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, x i * x j * dropAt (dropAt f i) j s

def change (r a b y : ℝ) := y * (r*a + b/2 + 2*a^2/3) + y^2*a/2

def cost (r a b : ℝ) := r*a^2 + a*b + 2*a^3/3

end ExcursionPoisson
-- END SHARED DEFINITIONS
