module

public import MayerRatios.ThresholdArcTilt
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace MayerRatios.Threshold.Curve

open Filter Topology MeasureTheory Complex Metric
open scoped Classical ComplexConjugate
noncomputable section

variable {a : ℝ} {τ : Measure ℝ}

theorem strict_log_deriv (ht : Thresholds a τ)
    (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s) {s : ℂ}
    (hy : s.im ∈ Set.Ioo 0 (Real.pi / a)) :
    HasStrictDerivAt (LogQ a τ) (G τ s) s := by
  have hd' : DifferentiableOn ℂ (LogQ a τ) (im ⁻¹' Set.Ioo 0 (Real.pi / a)) := by
    intro z hz
    exact (log_deriv ht hd (on_slit hz.1) (Set.Ioo_subset_Ico_self hz)).differentiableAt
      |>.differentiableWithinAt
  have ha := hd'.analyticAt (continuous_im.continuousAt (Ioo_mem_nhds hy.1 hy.2))
  rw [← (log_deriv ht hd (on_slit hy.1) (Set.Ioo_subset_Ico_self hy)).deriv]
  exact ha.hasStrictDerivAt

/-- Invert the logarithm first, then use height as the parameter on the inverse image
of the real line. -/
theorem inverse_height {f : ℂ → ℂ} {d s : ℂ}
    (h : HasStrictDerivAt f d s) (hp : 0 < d.im) (hr : (f s).im = 0) :
    ∃ v w : ℝ → ℝ, DifferentiableAt ℝ v s.im ∧ HasDerivAt w ((d⁻¹).im)⁻¹ s.im ∧
      ∀ᶠ y in 𝓝 s.im, f (pt (v y) y) = w y := by
  have hn := slitPlane_ne_zero (on_slit hp)
  have hn' : (d⁻¹).im < 0 := by
    rw [inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hp) (normSq_pos.mpr hn)
  let r := (f s).re
  have he : (r:ℂ) = f s := by
    apply Complex.ext <;> simp [r, hr]
  let R := h.localInverse f d s hn
  have ha : R (r:ℂ) = s := by
    rw [he]
    exact (h.eventually_left_inverse hn).self_of_nhds
  have hR : HasStrictDerivAt R d⁻¹ (r:ℂ) := he.symm ▸ h.to_localInverse hn
  let Y := fun x : ℝ => (R x).im
  have hY : HasStrictDerivAt Y (d⁻¹).im r := by
    simpa [Y] using (hR.mul_const (-I)).real_of_complex
  have hs : Y r = s.im := congrArg im ha
  let w := hY.localInverse Y (d⁻¹).im r hn'.ne
  have hw : HasDerivAt w ((d⁻¹).im)⁻¹ s.im := by
    rw [← hs]
    exact (hY.to_localInverse hn'.ne).hasDerivAt
  have hw' : w s.im = r := by
    rw [← hs]
    exact (hY.eventually_left_inverse hn'.ne).self_of_nhds
  let v := fun y => (R (w y)).re
  have hv : DifferentiableAt ℝ v s.im := by
    have hr' := hR.real_of_complex.hasDerivAt
    rw [← hw'] at hr'
    exact (hr'.comp s.im hw).differentiableAt
  refine ⟨v, w, hv, hw, ?_⟩
  have h₁ : ∀ᶠ y in 𝓝 s.im, Y (w y) = y := hs ▸ hY.eventually_right_inverse hn'.ne
  have hwc : Tendsto (fun y => (w y:ℂ)) (𝓝 s.im) (𝓝 (f s)) := by
    rw [← he, ← hw']
    exact continuous_ofReal.continuousAt.tendsto.comp hw.continuousAt
  filter_upwards [h₁, hwc.eventually (h.eventually_right_inverse hn)] with y h₂ h₃
  have ht' : pt (v y) y = R (w y) := by
    change (R (w y)).im = y at h₂
    exact (congrArg (pt (v y)) h₂.symm).trans (pt_parts _)
  rw [ht']
  exact h₃

def height (a : ℝ) (τ : Measure ℝ) (u : ℝ → ℝ) (y : ℝ) :=
  (LogQ a τ (pt (u y) y)).re

theorem interior_arc (ht : Thresholds a τ) (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s)
    {u : ℝ → ℝ} (hu : ∀ y ∈ Set.Ioo 0 (Real.pi / a), angle a τ (u y) y = 0)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / a)) :
    DifferentiableAt ℝ u y ∧ ∃ d, d < 0 ∧ HasDerivAt (height a τ u) d y := by
  let s := pt (u y) y
  have hs : s.im = y := pt_im _ _
  have hsy : s.im ∈ Set.Ioo 0 (Real.pi / a) := by rwa [hs]
  have hp := G_pos ht hsy
  obtain ⟨v, w, hv, hw, hw'⟩ := inverse_height (strict_log_deriv ht hd hsy) hp (hu y hy)
  rw [hs] at hv hw hw'
  have he : u =ᶠ[𝓝 y] v := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2, hw'] with z hz hz'
    apply (angle_mono ht hd hz).injective
    change angle a τ (u z) z = angle a τ (v z) z
    rw [hu z hz, angle, hz', ofReal_im]
  refine ⟨hv.congr_of_eventuallyEq he, _, ?_, hw.congr_of_eventuallyEq ?_⟩
  · rw [inv_lt_zero, inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hp)
      (normSq_pos.mpr (slitPlane_ne_zero (on_slit hp)))
  · filter_upwards [he, hw'] with z hz hz'
    rw [height, hz, hz', ofReal_re]

end
end MayerRatios.Threshold.Curve
