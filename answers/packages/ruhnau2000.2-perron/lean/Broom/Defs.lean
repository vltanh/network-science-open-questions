module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Broom

/-- A forest attached to a parent of weight p, with k children, m deeper
vertices and respective weight sums a (children) and s (deeper vertices). -/
inductive Forest (x : ℝ) : ℝ → ℕ → ℕ → ℝ → ℝ → Prop
  | nil {p} (hp : 0 ≤ p) : Forest x p 0 0 0 0
  | cons {p y a b s t : ℝ} {i j k m : ℕ}
      (hp : 0 ≤ p) (hy : 0 ≤ y) (edge : p + b ≤ x * y)
      (branch : Forest x y i j b t) (rest : Forest x p k m a s) :
      Forest x p (k+1) (i+j+m) (y+a) (b+t+s)

def SubAdd (f : ℕ → ℝ) := ∀ i j, f (i+j) ≤ f i + f j

structure Profile (x : ℝ) (r h : ℕ → ℝ) : Prop where
  rz : r 0 = 0
  hz : h 0 = 0
  rp : ∀ i, 0 ≤ r i
  hp : ∀ i, 0 ≤ h i
  rs : SubAdd r
  hs : SubAdd h
  step : ∀ i, r (i+1) * (x - r i) = 1
  mass : ∀ i, h (i+1) = r (i+1) * (1 + h i)

def gain (r : ℕ → ℝ) (i : ℕ) := r (i+1) - r 1

def tail (r h : ℕ → ℝ) (i : ℕ) := r (i+1) * h i

end Broom
-- END SHARED DEFINITIONS
