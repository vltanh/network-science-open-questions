module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace FiberBound

/-- Allowed sizes, child and parent incidences and outgoing counts. -/
def admissible (k m c x f : ℕ) : Prop :=
  (1 ≤ m ∧ m ≤ k ∧ c ≤ m ∧ x ≤ k ∧ f ≤ 1 ∧ (c = m → f = 0)) ∨
  (m = k+1 ∧ c = k ∧ x ≤ k ∧ f ≤ k) ∨
  (m = k+1 ∧ c = 0 ∧ x = 0 ∧ f ≤ k+1)

/-- Contribution of a fiber piece with the charge on tree edges included. -/
def load (k : ℕ) (u : ℝ) (c x f : ℕ) : ℝ :=
  (x:ℝ) * c + u * f - if x = k then u else 0

/-- Amount available to the piece, including its share of the edge budget. -/
def budget (k : ℕ) (u : ℝ) (m : ℕ) : ℝ :=
  if m = k+1 then (k:ℝ)^2 + (k-1:ℝ) * u else (k:ℝ)*m - u

def single (k : ℝ) : ℝ := k^3 / (k^2+1)

def packed (k : ℝ) : ℝ := k*(k+1) - 2*k/(k+1)

end FiberBound
-- END SHARED DEFINITIONS
