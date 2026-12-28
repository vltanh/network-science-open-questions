module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset Function Filter Topology MeasureTheory
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DenseMoments

def trees (c q : ℝ) := (q/c) * (1-q/2)

def missing (c q : ℝ) := q/c * (1+(c-q)+(c-q)^2/2)

def vertices (c q : ℝ) := 1 - missing c q

def edges (c q : ℝ) := (1-q)*(c-q)^2/(2*c)

def degreeVar (c q : ℝ) :=
  (c-q)^2*(1-q/c) + 2*edges c q - 4*(edges c q)^2/vertices c q

def sizeVar (c q : ℝ) :=
  trees c q * q / (2*(1-q)*(1-q/2)^2) + vertices c q * q / (1-q)^3 +
  edges c q * q*(1+q)/(1-q)^4

def slope (q : ℝ) := 1/(1-q/2) + q/(1-q)^2

def rate (c q : ℝ) := 2*edges c q / vertices c q - 2

/-- Entries of the symmetric precision matrix in tree and vertex coordinates. -/
def entryA (u b A B s : ℝ) := 1/u - 1/b + 4/A + s^2/B

def entryB (b A B s t d : ℝ) := -1/b - 2*d/A + s*t/B

def entryC (v b A B t d : ℝ) := 1/v - 1/b + d^2/A + t^2/B

def det (u v b A B s t d : ℝ) :=
  entryA u b A B s * entryC v b A B t d - (entryB b A B s t d)^2

/-- The residual slope and mean identities use the same tilt in both coefficients. -/
def precisionDet (c q : ℝ) :=
  det (trees c q) (vertices c q) (edges c q) (degreeVar c q) (sizeVar c q)
    (slope q) (1/(1-q)^2) (rate c q)

def phase (b t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * t * x) * Complex.exp (-(b:ℂ) * x^2)

end DenseMoments
-- END SHARED DEFINITIONS
