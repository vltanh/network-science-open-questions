module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Frieze

abbrev Vec := ℕ → ℝ

def mass2 (n : ℕ) (x : Vec) := ∑ i ∈ range n, x i ^ 2

def prodSum (n : ℕ) (x y : Vec) := ∑ i ∈ range n, x i * y i

def leftVal (x : Vec) (i : ℕ) := if i = 0 then 0 else x (i-1)

def trim (n : ℕ) (x : Vec) (i : ℕ) := if i < n then x i else 0

def hop (n : ℕ) (x : Vec) (i : ℕ) := leftVal x i + trim n x (i+1)

def bd (n : ℕ) (x : Vec) (i : ℕ) := trim n x i - leftVal x i

def jump (x : Vec) (i : ℕ) := x i - x (i+1)

def Ground (n : ℕ) (c : ℝ) (w : Vec) :=
  ∀ i < n, 0 < w i ∧ hop n w i ≤ c * w i

def IsGap {X : Type} (V E : X → ℝ) (g : ℝ) :=
  (∀ f, g * V f ≤ E f) ∧ ∃ f, 0 < V f ∧ E f = g * V f

def stepA (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(5*p 0+p 1+p 2+p 3)/8, (p 0+7*p 1)/8, (p 0+7*p 2)/8, (p 0+7*p 3)/8]

def stepF (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let a := (p 0+p 1+p 2)/6
  let b := (p 0+p 3)/4
  ![a+b, a+p 1/2, a+p 2/2, b+p 3/2]

def tv (p : Fin 4 → ℝ) :=
  (|p 0-1/4| + |p 1-1/4| + |p 2-1/4| + |p 3-1/4|)/2

end Frieze
-- END SHARED DEFINITIONS
