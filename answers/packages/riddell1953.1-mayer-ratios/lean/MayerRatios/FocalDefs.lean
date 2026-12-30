module

public import MayerRatios.SoftPath

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

def center : ℂ := horizontal (Real.log 2)
def focus (L : ℝ) (v : ℂ) := center + v / L
def scaled (L : ℝ) (v : ℂ) := (L:ℂ) * deriv (tilt L) (focus L v)
def model (v : ℂ) := v/2 + deriv Slit.correction center
def seed := -2 * deriv Slit.correction center

/-- Holomorphic functions with a locally uniform limit and eventual local domains. -/
structure Converges (F : ℝ → ℂ → ℂ) (G : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ G
  regular : ∀ z : ℂ, ∀ᶠ p : ℝ × ℂ in (atTop : Filter ℝ) ×ˢ 𝓝 z,
    AnalyticAt ℂ (F p.1) p.2
  limit : ∀ z : ℂ, Tendsto (fun p : ℝ × ℂ => F p.1 p.2)
    ((atTop : Filter ℝ) ×ˢ 𝓝 z) (𝓝 (G z))

/-- A compact part of the path from an initial vertical segment to a simple critical point. -/
structure Route (b x e : ℝ) (K : Set ℂ) (c : ℂ) : Prop where
  starts : 0 < x
  rises : 0 < e
  anchor : 0 < (change b x).re
  slope : ∀ y ∈ Set.Icc (0:ℝ) e, factor b (vertical x y) ≠ 0 ∧
    0 < (deriv (change b) (vertical x y)).re
  joined : vertical x e ∈ K
  compact : IsCompact K
  connected : IsPreconnected K
  upper : ∀ s ∈ K, factor b s ≠ 0 ∧ 0 < (change b s).im
  endpoint : c ∈ K
  critical : deriv (change b) c = 0
  simple : deriv (deriv (change b)) c ≠ 0

end
end MayerRatios.Focal
