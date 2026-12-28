module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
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
namespace DyadScore

def variance (p : ℝ) := p * (1-p)

def innovation (p q a b x y : ℝ) :=
  a * (x-p) + b * (y-q) + (x-p) * (y-q)

/-- Mean under independent Bernoulli coordinates. -/
def dyad (p q : ℝ) (f : ℝ → ℝ → ℝ) :=
  (1-p)*(1-q)*f 0 0 + (1-p)*q*f 0 1 + p*(1-q)*f 1 0 + p*q*f 1 1

def bracket {V : Type} [Fintype V] (v f g : V → ℝ) :=
  ∑ i, v i * f i * g i

def dot {V : Type} [Fintype V] (f g : V → ℝ) :=
  ∑ i, f i * g i

/-- Mutual count or fitted mean for a list of ordered arcs with reversal σ. -/
def pairs {V : Type} [Fintype V] (σ : Equiv.Perm V) (p : V → ℝ) :=
  (∑ i, p i * p (σ i)) / 2

def band {V : Type} [Fintype V] (p Y : V → ℝ) (r : ℝ) :=
  ∑ i, if Y i ≤ r then p i else 0

/-- Population scale for the contrast between the same-type and mixed cells. -/
def scale (x y z : ℝ) := 4 / variance x + 8 / variance y + 4 / variance z

def contrast (x y z : ℝ) := (x + z - 2*y) / scale x y z

def bias (x y z : ℝ) :=
  2 * contrast x y z *
    ((y-x) / ((variance x + variance y)/2) + (y-z) / ((variance y + variance z)/2))

def information (x y z : ℝ) :=
  (contrast x y z)^2 * scale x y z +
    ((variance x)^2 + 2*(variance y)^2 + (variance z)^2) / 8

def gain (m a b : ℝ) := m * Real.log b - a * (b-1)

end DyadScore
-- END SHARED DEFINITIONS
