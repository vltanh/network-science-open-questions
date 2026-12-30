module

public import MayerRatios.ThresholdForm
public import MayerRatios.ThresholdLog
public import MayerRatios.ThresholdResidue

@[expose] public section

namespace MayerRatios.Threshold

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {a : ℝ} {D u : ℝ → ℝ} {q : ℝ → ℝ} {τ : Measure ℝ}

def pressureIntegral (a : ℝ) (D : ℝ → ℝ) (z : ℂ) :=
  (∫ y in Set.Icc 0 (Real.pi/a), Complex.log (1+z*(D y:ℂ))) / Real.pi

@[simp] lemma pressureIntegral_zero (a : ℝ) (D : ℝ → ℝ) : pressureIntegral a D 0 = 0 := by
  simp [pressureIntegral]

lemma flat_left (h : ℝ → ℝ) (hc : ContinuousAt h 0)
    (hd : ∀ᶠ x in 𝓝[<] (0:ℝ), HasDerivAt h 0 x) :
    ∀ᶠ x in 𝓝[<] (0:ℝ), h x = h 0 := by
  obtain ⟨b,hb,hu⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hd
  filter_upwards [Ico_mem_nhdsLT hb] with x hx
  have hd' : ContinuousOn h (Set.Icc x 0) := by
    intro y hy
    rcases hy.2.eq_or_lt with he|ht
    · exact he.symm ▸ hc.continuousWithinAt
    exact (show HasDerivAt h 0 y from hu
      (show y ∈ Set.Ico b 0 from ⟨hx.1.trans hy.1,ht⟩)).continuousAt.continuousWithinAt
  obtain ⟨y,_,he⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hx.2 hd'
    (fun y hy => hu ⟨hx.1.trans hy.1.le,hy.2⟩)
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
    (sub_pos.mpr hx.2).ne')).symm

lemma pressure_germ (ht : Thresholds a τ) (hc : Arc a (F τ) u D)
    (hr : residue a (F τ) D) :
    ∀ᶠ (x : ℝ) in 𝓝[>] (0:ℝ), pressureIntegral a D (↑x) =
      (physicalPressure (thresholdGas τ) (Real.log x) : ℂ) := by
  obtain ⟨q,hq,h₀,_,he⟩ := Jacobi.germ (thresholdTransform ht).1
  have hP (x : ℝ) (hx : x ≤ 0) :
      HasDerivAt (fun y : ℝ => (pressureIntegral a D (↑(-y))).re) (-stieltjes a D x) x := by
    have h := ((integrated ht.pos hc).2.2 (-x) (neg_nonneg.mpr hx)).2.2.real_of_complex
    have hv := h.comp x (hasDerivAt_id' x).neg
    simpa only [pressureIntegral,stieltjes,neg_mul,← sub_eq_add_neg,Complex.ofReal_re,
      mul_neg,mul_one,Function.comp_def,Pi.neg_apply] using hv
  let H := fun x : ℝ => q x + (pressureIntegral a D (↑(-x))).re
  have hh : ∀ᶠ x in 𝓝[<] (0:ℝ), H x = H 0 := by
    refine flat_left _ (hq.continuousAt.add (hP 0 le_rfl).continuousAt) ?_
    filter_upwards [self_mem_nhdsWithin,hq.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      stieltjes_germ ht hq he hr] with x hx ha h
    refine (ha.differentiableAt.hasDerivAt.add (hP x (le_of_lt hx))).congr_deriv ?_
    rw [h,add_neg_cancel]
  have hn : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_neg.continuousWithinAt
      (x := (0:ℝ)) (s := Set.Ioi 0)).tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact neg_lt_zero.mpr hx
  filter_upwards [self_mem_nhdsWithin,hn.eventually hh,hn.eventually he] with x hx h h'
  apply Complex.ext
  · simp only [H,h',h₀,neg_neg,neg_zero,Complex.ofReal_zero,pressureIntegral_zero,
      Complex.zero_re,add_zero] at h
    rw [Complex.ofReal_re]
    linarith only [h]
  · exact ((integrated ht.pos hc).2.2 x (le_of_lt hx)).1

end
end MayerRatios.Threshold
