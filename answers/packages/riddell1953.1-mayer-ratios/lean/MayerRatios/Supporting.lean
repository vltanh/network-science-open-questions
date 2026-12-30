module

public import MayerRatios.Canonical
public import MayerRatios.HotSlope

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing

/-- Convergence of the centered pressure controls every supporting slope. -/
theorem supportingLimit {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ ρ, supportsLine (physicalPressure hardCore) t ρ →
      |t * (1 - ρ / closeDensity) - 3| < ε := by
  intro ε hε
  let η := min (1/2:ℝ) (ε/12)
  have hη : 0 < η := by dsimp [η]; positivity
  have hsmall : η ≤ 1/2 := min_le_left _ _
  have hmargin : 6 * η^2 < ε * η := by
    have : 6 * η < ε := by linarith [show η ≤ ε / 12 from min_le_right _ _]
    nlinarith [mul_lt_mul_of_pos_right this hη]
  have side (h : ℝ) (hh : -(1/2:ℝ) ≤ h) (hh' : h^2 = η^2) :
      ∀ᶠ t in atTop, ∀ ρ, supportsLine (physicalPressure hardCore) t ρ →
        -(ε * η) < h * (t * (1 - ρ / closeDensity) - 3) := by
    have ht : Tendsto (fun t : ℝ => t*(1+h)) atTop atTop :=
      tendsto_id.atTop_mul_const (by linarith)
    have hs : Tendsto (fun t => -6*h^2 + excess t - excess (t*(1+h))) atTop
        (𝓝 (-6*h^2 + γ - γ)) := (hp.const_add _).sub (hp.comp ht)
    filter_upwards [eventually_gt_atTop 0,
      hs.eventually (lt_mem_nhds (show -(ε*η) < -6*h^2 + γ - γ by linarith))] with t ht hb
    exact fun ρ hr => hb.trans_le (supported_secant ht hh hr)
  filter_upwards [side η (by linarith) rfl,side (-η) (by linarith) (neg_sq η)] with t ha hb
  intro ρ hr
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ hη.le
    linarith only [ha ρ hr]
  apply lt_of_mul_lt_mul_left _ hη.le
  linarith only [hb ρ hr]

end
end MayerRatios
