module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset

-- BEGIN SHARED DEFINITIONS
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B]

/-- Members assigned to a label. -/
def block [Fintype V] (p : V → B) (i : B) : Finset V :=
  univ.filter fun u => p u = i

/-- Equal block cardinalities. -/
def Balanced [Fintype V] (p : V → B) (n : ℕ) : Prop :=
  ∀ i, #(block p i) = n

/-- A swap of two labels, leaving every other vertex fixed. -/
def exchange (p : V → B) (u v t : V) : B :=
  if t = u then p v else if t = v then p u else p t

/-- External cost with ordered pairs. -/
def cut [Fintype V] (w : V → V → ℝ) (p : V → B) : ℝ :=
  ∑ u, ∑ v, if p u = p v then 0 else w u v

/-- A hierarchy of sets, allowing disjoint branches. -/
def Hierarchy (L : Finset (Finset V)) : Prop :=
  ∀ S ∈ L, ∀ T ∈ L, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

/-- Off-diagonal costs agree with a sum of offsets minus penalties for
    membership in common clusters. -/
def Represents (w : V → V → ℝ) (a : V → ℝ) (L : Finset (Finset V))
    (c : Finset V → ℝ) : Prop :=
  ∀ u v, u ≠ v → w u v = a u + a v - ∑ S ∈ L, if u ∈ S ∧ v ∈ S then c S else 0

/-- Occupancy penalty of one cluster. -/
def square [Fintype V] [Fintype B] (p : V → B) (S : Finset V) : ℝ :=
  ∑ i, (↑(#(S ∩ block p i)) : ℝ) ^ 2

/-- Sum of squared occupancies with the prescribed coefficients. -/
def energy [Fintype V] [Fintype B] (L : Finset (Finset V)) (c : Finset V → ℝ)
    (p : V → B) : ℝ := ∑ S ∈ L, c S * square p S

/-- Upper bounds on the reduction in ordered cost of a single swap. -/
def Bounds [Fintype V] (w : V → V → ℝ) (p : V → B) (g : B → B → ℝ) : Prop :=
  ∀ u v, cut w p - cut w (exchange p u v) ≤ g (p u) (p v)

/-- No sum in a quartet of distinct vertices strictly dominates both others. -/
def FourPoint (w : V → V → ℝ) : Prop :=
  ∀ u v s t, u ≠ v → u ≠ s → u ≠ t → v ≠ s → v ≠ t → s ≠ t →
    w u v + w s t ≤ max (w u s + w v t) (w u t + w v s)

end BalancedExchange
-- END SHARED DEFINITIONS
