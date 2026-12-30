module

public import MayerRatios.RodsDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The Boltzmann factor is the distribution function of the gap threshold. -/
def allowed (τ : Measure ℝ) (x : ℝ) := τ.real (Set.Iic x)

/-- Midpoint log concavity of the probability of admitting a gap. -/
def LogGaps (τ : Measure ℝ) : Prop :=
  ∀ x h : ℝ, 0 < h → allowed τ x * allowed τ (x+2*h) ≤ allowed τ (x+h)^2

def cumulative (w : ℕ → ℝ) (i : ℕ) := ∑ k ∈ range (i+1), w k

/-- Log concavity of the discrete cumulative probabilities. -/
def LogGrid (w : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → cumulative w i * cumulative w (j+1) ≤
    cumulative w (i+1) * cumulative w j

abbrev Sites := List (ℝ × ℝ)

def atSites (A : Sites) : Measure Axis :=
  (A.map fun p => ENNReal.ofReal p.2 • Measure.dirac (fun _ : Fin 1 => p.1)).sum

def attenuate (τ : Measure ℝ) (t : ℝ) (p : ℝ × ℝ) :=
  (p.1, p.2 * allowed τ |t-p.1|)

/-- The empty and occupied choices at the first site. -/
def evaluate (τ : Measure ℝ) (z : ℂ) (A : Sites) : ℂ :=
  match A with
  | [] => 1
  | (x,b)::B => evaluate τ z B +
      (b:ℂ) * z * evaluate τ z (B.map (attenuate τ x))
termination_by A.length
decreasing_by all_goals simp

/-- Facing triples. Each central site excludes the other sites in its own group. -/
def facing (x h d a t : ℝ) : Sites :=
  [(-d,t),(-h,t^2*a),(0,t),(x,t),(x+h,t^2*a),(x+d,t)]

end
end MayerRatios.Rods
