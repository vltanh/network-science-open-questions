module

public import MayerRatios.UpperPressureRay
public import MayerRatios.Positive

@[expose] public section

namespace MayerRatios.Slit

open Filter Topology MeasureTheory Up
open scoped Classical
noncomputable section

/-- A compact moment representation after a shift extends the pressure into the upper half-plane. -/
theorem upperPressure {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (j : ℕ) {μ : Measure ℝ} (hm : IsFiniteMeasure μ)
    {R : ℝ} (hr : 0 < R) (hs : ∀ᵐ t ∂μ, |t| ≤ R)
    (he : ∀ n : ℕ, (∫ t, t^n ∂μ) = moment f (n+j)) :
    ∃ r : ℝ, 0 < r ∧ ∃ P : ℂ → ℂ,
      AnalyticOnNhd ℂ P {z | 0 < z.im ∨ ‖z‖ < r} ∧
      ∀ᶠ x : ℝ in 𝓝[>] 0, P x = (physicalPressure f (Real.log x) : ℂ) := by
  have ha := analytic_series hr hs (moment f) j
  refine ⟨R⁻¹, inv_pos.mpr hr, radial (series (moment f) j μ), radial_analytic hr ha, ?_⟩
  have hp : 0 < radius f := inv_pos.mpr (mul_pos hf.pos (Real.exp_pos _))
  filter_upwards [Ioo_mem_nhdsGT hp, Ioo_mem_nhdsGT (inv_pos.mpr hr)] with x hx hx'
  have hz : ‖(x:ℂ)‖ < R⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx'.2
  refine radial_eq f ha (fun _ hw => series_sum hr hs he hw) hz ?_
  have hv := pressureSeries hd hf (Real.log x) ((Real.exp_log hx.1).le.trans hx.2.le)
  rw [Real.exp_log hx.1] at hv
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using Complex.hasSum_ofReal.mpr hv

end
end MayerRatios.Slit
