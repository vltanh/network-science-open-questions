module

public import CliqueSubdivisions.Pivot

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Pivot Forest Histogram

structure Bounds (D : ℕ) (α : ℝ) : Prop where
  degree : 4 ≤ D
  pos : 0 < α
  upper : α ≤ min (1/(2*((D:ℝ)+1))) (((D:ℝ)-3)/(512*D))

def targets (α : ℝ) (n : ℕ) := ⌊(n:ℝ)^α⌋₊

def effort (D B : ℕ) := 65536 * (max D B+1)^12

/-- Tilt for which the degree D Poisson rate has order n^γ. -/
def saddle (D : ℕ) (γ : ℝ) (n : ℕ) := (n:ℝ)^((γ-1)/D)

def location (D : ℕ) (γ : ℝ) (n : ℕ) := (n:ℝ)^(γ/D)/2

def start (D : ℕ) (α : ℝ) := location D (-α)

def finish (D : ℕ) (α : ℝ) := location D (3*α/2)

def windowError (D : ℕ) (α : ℝ) (n : ℕ) :=
  let B := targets α n
  let a := start D α n
  let c := finish D α n
  let C := budget a c
  B * (2*(2*c)*(16 * (Arms.risk (max D B) (effort D B) * (((B*D*(D+1):ℕ):ℝ)*C))))

end

end CliqueSubdivisions.GrowingPivot.Bracket
