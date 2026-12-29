module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace SpinLimits

def layer (s : Finset ℕ) (w y : ℕ → ℝ) :=
  ∑ i ∈ s, w i * y i

def overlap (t x y : ℝ) := max (min (t-x) (t-y) - max (-x) (-y)) 0

def mesh (b : ℝ) (n : ℕ) := (1/b)^(n+2)

def rightQ (F : ℝ → ℝ) (h : ℝ) := (F (1+h)-F 1)/h

def leftQ (F : ℝ → ℝ) (h : ℝ) := (F (1-h)-F 1)/(-h)

def Concentrated (F : ℝ → ℝ) :=
  ∃ b l A : ℝ, 1 < l ∧ l < b ∧ 0 < A ∧
    ∀ n : ℕ, A * mesh l n ≤ F (1+mesh b n) - F (1-mesh b n)

def Corner (F : ℝ → ℝ) :=
  ∃ b A : ℝ, 1 < b ∧ 0 < A ∧
    ∀ n : ℕ, A ≤ rightQ F (mesh b n) - leftQ F (mesh b n)

def Obstruction (V : ℝ → ℝ) :=
  Concentrated (deriv V) ∨ Corner (deriv (deriv V))

def Thin (M : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ t : ℝ, 0 < t → M t ≤ A*t+ε*t^2

end SpinLimits
-- END SHARED DEFINITIONS
