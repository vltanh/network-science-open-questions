module

public import DisjointDensity.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

/-- Reciprocal choices of the eligibility multiplier are equally likely. -/
abbrev Bias := ℕ × ℕ × ℕ

def mixWeights : List (ℕ × ℕ) :=
  [(10,531121),(11,90833),(12,102740),(13,69634),(14,142785),(15,27540),
   (16,12616),(17,16867),(18,3113),(19,1114),(20,1637)]

def biases : List Bias :=
  mixWeights.flatMap fun (u,w) => [(u,10,w),(10,u,w)]

def scoreCurve (c R : ℝ) :=
  let k := 7 / (44 * (c + 1 / c))
  if R ≤ c ^ 2 then R / (2*c) + k / c ^ 2
  else max (c / 2) (c / 2 - k + k * (1 + c ^ 2) / R)

def mixture (R : ℝ) :=
  ((biases.map fun (u,v,w) => (w:ℝ) * scoreCurve (u/v) R).sum) / 2000000

def hemisphere (ρ : ℝ) := 1/2 + Real.arcsin ρ / Real.pi

end DisjointDensity
