module

public import MayerRatios.Defs

@[expose] public section

namespace MayerRatios.Threshold

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Moment generating function of the threshold. -/
def F (τ : Measure ℝ) (s : ℂ) := ∫ t, Complex.exp ((t:ℂ)*s) ∂τ

def dF (τ : Measure ℝ) (s : ℂ) := ∫ t, (t:ℂ)*Complex.exp ((t:ℂ)*s) ∂τ

/-- Bounds on the transform used to integrate the pressure derivative. -/
structure Transform (a : ℝ) (G : ℂ → ℂ) : Prop where
  pos : 0 < a
  entire : Differentiable ℂ G
  real : ∀ x : ℝ, (G x).im = 0
  derivReal : ∀ x : ℝ, (deriv G x).im = 0
  decay : ∀ s : ℂ, s.re ≤ 0 → ‖G s‖ ≤ Real.exp (a*s.re)
  bounded : ∀ M : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ≤ M → ‖deriv G s‖ ≤ C

/-- The upper arc on which the quotient G(s)/s is positive and decreasing. -/
structure Arc (a : ℝ) (G : ℂ → ℂ) (u D : ℝ → ℝ) : Prop where
  start : 0 < u 0
  cont : ContinuousOn u (Set.Ico 0 (Real.pi / a))
  diff : ∀ y ∈ Set.Ioo 0 (Real.pi / a), DifferentiableAt ℝ u y
  limit : Tendsto u (𝓝[<] (Real.pi / a)) atBot
  upper : ∃ M : ℝ, ∀ y ∈ Set.Ico 0 (Real.pi / a), u y < M
  contD : ContinuousOn D (Set.Icc 0 (Real.pi / a))
  anti : StrictAntiOn D (Set.Icc 0 (Real.pi / a))
  last : D (Real.pi / a) = 0
  eqn : ∀ y ∈ Set.Ico 0 (Real.pi / a),
    let s := (u y:ℂ) + (y:ℂ)*Complex.I
    G s = D y * s

end
end MayerRatios.Threshold
