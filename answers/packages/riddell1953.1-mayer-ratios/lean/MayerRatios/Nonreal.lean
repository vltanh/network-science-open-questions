module

public import MayerRatios.SlitExpansion
public import MayerRatios.SlitPath
public import MayerRatios.SlitIdentify

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit

/-- No single analytic pressure on the upper and right half-planes extends the physical law. -/
theorem nonrealObstruction :
    ∀ᶠ L : ℝ in atTop,
      let b := 3 * (1 + Real.exp (-L) / L)
      Repulsive (shell b) ∧
      ¬ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 < z.im ∨ 0 < z.re} ∧
        ∀ t : ℝ, F (Real.exp t) = (physicalPressure (shell b) t : ℂ) := by
  filter_upwards [eventually_gt_atTop (2:ℝ),arc_signs tilt expansion] with L hL hs
  refine ⟨Jacobi.gas_shell _,?_⟩
  rintro ⟨F,hF,he⟩
  exact obstruct hL hs.1 hs.2.1 hs.2.2 hF
    (fun t => by rw [he,Complex.ofReal_im]) (real_identity hL he)

end
end MayerRatios
