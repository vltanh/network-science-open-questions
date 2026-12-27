module

public import SparseColours.Relations
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Real-valued smoothing kernels and finite mixtures. -/

@[expose] public section

namespace SparseColours

open Filter Topology

noncomputable section

/-- The required properties of a centred Gaussian distribution function. -/
structure WindowKernel (F : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < F x
  strict : StrictMono F
  continuous : Continuous F
  symmetric : ∀ x, F (-x) = 1 - F x
  left : Tendsto F atBot (𝓝 0)
  bound : ∃ d : ℝ, 0 < d ∧ ∀ x y, |F x - F y| ≤ d * |x - y|

/-- Evaluate the mixture at x. Its centres have already been normalised. -/
def mix {A : Type*} [Fintype A] (F : ℝ → ℝ) (z : A → ℝ) (x : ℝ) : ℝ :=
  avg fun a => F (x - z a)

/-- Conditional Laplace transform of a sequence of exponential spacings. -/
def spacing (rate : ℕ → ℝ) (start len : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.range len, rate (start + i) / (rate (start + i) + t)

end

end SparseColours
