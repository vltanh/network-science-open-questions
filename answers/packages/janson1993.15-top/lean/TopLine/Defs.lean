module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TopLine

/-- Coefficient for gaining one kernel vertex from v vertices and m edges. -/
def one (m v : ℝ) := v*(m+3/2)+(v+1)*(m+1/2)

/-- Coefficient for gaining two kernel vertices. -/
def two (m : ℝ) := (m+1/2)*(m+5/2)

/-- Coefficients in the recurrence at fixed excess after clearing 2m. -/
def left (m v : ℝ) := 2*m*(v+m+3/2)+(v+1)^2

def middle (m v : ℝ) := 2*m*(m+3/2)+one m (v+1)

/-- Normalized factorials in the moment comparison. -/
def firstMoment (p : ℝ) (k : ℕ) : ℝ := k/p

def secondMoment (p : ℝ) (k : ℕ) : ℝ := k*((k:ℝ)-1)/(p*(p+1))

def thirdMoment (p : ℝ) (k : ℕ) : ℝ := k*((k:ℝ)-1)*((k:ℝ)-2)/(p*(p+1)*(p+2))

/-- Ratio of consecutive limiting moments of the cube. -/
def shift (m : ℝ) := 2*m*(m+3/2)*(m+7/2)/(m+1/2)

/-- Moments of the proposed mixture of squared gamma variables. -/
def model (m : ℝ) (j : ℕ) :=
  (9/2:ℝ)^j * (∏ k ∈ range (2*j), (2*m/3+k)) * (2*m+6*j+1)/(2*m+1)

/-- Failure probability along the leading transition at m kernel edges. -/
def hazard (m : ℝ) := 5/(4*two m)

/-- Ratio of the first lower coefficient to the leading unrestricted coefficient. -/
def adjacent (r : ℝ) := 3*r*(2*r-1)/(6*r-1)

/-- Clean propagation multiplier for the normalized coefficient difference. -/
def product (r : ℕ) : ℝ :=
  ∏ j ∈ Ico 1 r, (3*(j:ℝ)-1)/(3*j)

end TopLine
-- END SHARED DEFINITIONS
