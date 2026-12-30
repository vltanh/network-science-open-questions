module

public import MayerRatios.ThresholdDefs

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Log concavity of equally spaced interval masses, including the absence of holes. -/
def IntervalLaw (τ : Measure ℝ) : Prop :=
  ∀ u v h : ℝ, u+h ≤ v → 0 < h →
    τ.real (Set.Ico u (u+h)) * τ.real (Set.Ico (v+h) (v+2*h)) ≤
    τ.real (Set.Ico (u+h) (u+2*h)) * τ.real (Set.Ico v (v+h))

/-- A nonnegative log-concave sequence supported in the first n positions. -/
structure Weights (n : ℕ) (w : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  tail : ∀ i, n ≤ i → w i = 0
  pair : ∀ i j, i ≤ j → w i * w (j+1) ≤ w (i+1) * w j

/-- Weights with a constant ratio on an interval of indices. -/
def Block (n : ℕ) (w : ℕ → ℝ) : Prop :=
  ∃ l m : ℕ, l + m ≤ n ∧ ∃ c q : ℝ, 0 ≤ c ∧ 0 < q ∧
    ∀ i, w i = if l ≤ i ∧ i < l + m then c * q^(i-l) else 0

def wave (n : ℕ) (w : ℕ → ℝ) (y : ℝ) : ℂ :=
  ∑ i ∈ range n, (w i : ℂ) * Complex.exp (-((i:ℂ) * (y:ℂ)) * Complex.I)

/-- Comparison over a half turn, extended to all frequencies below the grid cutoff. -/
def GridComparison : Prop :=
  ∀ (n : ℕ) (w : ℕ → ℝ), Weights n w → ∀ y v : ℝ,
    0 < y → n*y ≤ Real.pi → y ≤ v → v ≤ Real.pi →
    ‖wave n w v‖ ≤ ‖wave n w y‖

end
end MayerRatios.Concave
