module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Posterior

variable {X Y : Type} [Fintype X] [Fintype Y]

def output (a : X → ℝ) (p : X → Y → ℝ) (y : Y) : ℝ := ∑ x, a x * p x y

def score (a : X → ℝ) (p : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  Real.log (p x y) - Real.log (output a p y)

def average (a : X → ℝ) (p f : X → Y → ℝ) : ℝ :=
  ∑ x, a x * ∑ y, p x y * f x y

def info (a : X → ℝ) (p : X → Y → ℝ) : ℝ := average a p (score a p)

def submodular [Lattice Y] (f : Y → ℝ) : Prop :=
  ∀ y z, f (y ⊓ z) + f (y ⊔ z) ≤ f y + f z

def dominates [Lattice Y] (p q : X → Y → ℝ) : Prop :=
  ∀ (x : X) (f : Y → ℝ), submodular f → ∑ y, p x y * f y ≤ ∑ y, q x y * f y

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]

def marginal (p : X → (∀ i, A i) → ℝ) (i : ι) (x : X) (z : A i) : ℝ :=
  ∑ y, if y i = z then p x y else 0

def separate (p : X → (∀ i, A i) → ℝ) (x : X) (y : ∀ i, A i) : ℝ :=
  ∏ i, marginal p i x (y i)

end Posterior
-- END SHARED DEFINITIONS
