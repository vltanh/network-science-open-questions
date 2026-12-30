module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Reversal

variable {V I : Type}

def bottom (q : I → ℝ) (a : ℝ) := (∀ i, a ≤ q i) ∧ ∃ i, q i = a

def gap (a C : ℝ) := a / (2*C)

/-- Labels at opposite ends of an edge correspond by a permutation. -/
structure Frame (V I : Type) where
  go : V → I → V
  turn : V → I → (I ≃ I)
  back : ∀ x i, go (go x i) (turn x i i) = x
  label : ∀ x i, turn (go x i) (turn x i i) (turn x i i) = i
  square : ∀ x i j, i ≠ j → go (go x i) (turn x i j) = go (go x j) (turn x j i)

def edge (a b : ℝ) := a * (Real.log a - Real.log b)

variable [Fintype I]

def walk (S : Frame V I) (f : V → ℝ) (x : V) :=
  ((Fintype.card I : ℝ) * f x + ∑ i, f (S.go x i)) / (2*Fintype.card I)

def around (S : Frame V I) (f : V → ℝ) (x : V) (i : I) :=
  edge (f x) (f (S.go x i))

variable [Fintype V]

def cost (S : Frame V I) (f : V → ℝ) := ∑ x, ∑ i, around S f x i

def raw (f : V → ℝ) := ∑ x, f x * Real.log (f x)

def totalSign (h : I → V → ℝ) (x : V) := ∑ i, h i x

def moment (p g : V → ℝ) := ∑ x, p x * g x

def law (p : V → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def variation (p q : V → ℝ) := (∑ x, |p x - q x|) / 2

/-- Each distinguished sign toggles with probability 1/(2B), at most one per step. -/
structure Flips (p : V → V → ℝ) (h : I → V → ℝ) (B : ℝ) : Prop where
  pos : 2 ≤ B
  pmf : ∀ x, law (p x)
  sign : ∀ i x, (h i x)^2 = 1
  rule : ∀ x (g : ℝ → ℝ),
    2*B * (moment (p x) (fun y => g (totalSign h y)) - g (totalSign h x)) =
      ∑ i, (g (totalSign h x - 2*h i x) - g (totalSign h x))

def row (p : V → V → ℝ) (x : V) : ℕ → V → ℝ
  | 0 => fun y => if y = x then 1 else 0
  | t+1 => fun y => ∑ z, row p x t z * p z y

end Reversal
-- END SHARED DEFINITIONS
