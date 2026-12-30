module

public import MayerRatios.ThresholdLawAnalytic
public import MayerRatios.ThresholdLawGap

@[expose] public section

namespace MayerRatios.Threshold

open Filter Topology MeasureTheory Jacobi
open scoped Classical
noncomputable section

variable {a : ℝ} {τ : Measure ℝ}

/-- The Laplace transform of a threshold gap at positive real argument. -/
lemma threshold_gap (ht : Thresholds a τ) {s : ℝ} (hs : 0 < s) :
    Jacobi.transform (thresholdGas τ) s ((F τ (↑(-s))).re / s) := by
  have he := Barrier.Interval.real_transform (nearest_threshold ht) hs
  rw [average_gap ht hs] at he
  rw [(threshold_real τ (-s)).1,Complex.ofReal_re]
  exact he

/-- The pressure satisfies the inverse gap equation at every positive activity. -/
lemma threshold_pressure (ht : Thresholds a τ) (t : ℝ) :
    let P := physicalPressure (thresholdGas τ) t
    0 < P ∧ (P:ℂ) = Real.exp t * F τ (-P) := by
  let P := physicalPressure (thresholdGas τ) t
  have hf := (nearest_threshold ht).toRepulsive
  have hp : 0 ≤ P := ((thermodynamic (by decide) hf).2.1 t).1
  have hc : Continuous (fun y : ℝ => Real.exp t * (F τ (↑(-y))).re) := by
    have h := (analytic_threshold ht).entire.continuous
    exact continuous_const.mul (Complex.continuous_re.comp (h.comp
      (Complex.continuous_ofReal.comp continuous_id.neg)))
  have hw {y : ℝ} (hy : 0 < y) : 0 < (F τ (↑(-y))).re / y :=
    div_pos (positive_threshold ht _).1 hy
  have hu : Real.exp t * (F τ (↑(-P))).re ≤ P := by
    refine le_of_tendsto_of_tendsto (hc.continuousWithinAt (x := P) (s := Set.Ioi P))
      continuous_id.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hs := hp.trans_lt (show P < y from hy)
    have hb := above_pressure hf t hy (hw hs) (threshold_gap ht hs)
    rwa [← mul_div_assoc,div_le_iff₀ hs,one_mul] at hb
  have hP : 0 < P := (mul_pos (Real.exp_pos t) (positive_threshold ht _).1).trans_le hu
  have hl : P ≤ Real.exp t * (F τ (↑(-P))).re := by
    refine le_of_tendsto_of_tendsto (continuous_id.continuousWithinAt (x := P) (s := Set.Iio P))
      hc.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hP)]
      with y hy hs
    have hb := below_pressure hf t hs (hw hs) (threshold_gap ht hs) hy
    rwa [← mul_div_assoc,le_div_iff₀ hs,one_mul] at hb
  refine ⟨hP,?_⟩
  have he := le_antisymm hl hu
  rw [(threshold_real τ (-P)).1,Complex.ofReal_re] at he
  rw [← Complex.ofReal_neg,(threshold_real τ (-P)).1,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal he

/-- Holomorphic gap transform, including its derivative, and the inverse pressure law. -/
theorem thresholdTransform {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    Repulsive (thresholdGas τ) ∧ Transform a (F τ) ∧
    (∀ s, HasDerivAt (F τ) (dF τ s) s) ∧
    (∀ x : ℝ, 0 < (F τ x).re ∧ 0 < (dF τ x).re) ∧
    ∀ t : ℝ, let P := physicalPressure (thresholdGas τ) t
      0 < P ∧ (P:ℂ) = Real.exp t * F τ (-P) := by
  exact ⟨(nearest_threshold ht).toRepulsive,analytic_threshold ht,derivative_threshold ht,
    positive_threshold ht,threshold_pressure ht⟩

end
end MayerRatios.Threshold
