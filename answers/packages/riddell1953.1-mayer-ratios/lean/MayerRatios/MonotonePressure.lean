module

public import MayerRatios.ThresholdCut

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Threshold Metric
open scoped NNReal

lemma Threshold.graph_expansion {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {P : ℂ → ℂ} (ha : AnalyticOnNhd ℂ P (ball 0 (radius f)))
    (hp : ∀ t : ℝ, P (Real.exp t) = (physicalPressure f t : ℂ)) :
    ∀ z : ℂ, ‖z‖ < radius f → HasSum (fun n => (graphMayer f n : ℂ)*z^n) (P z) := by
  let a := fun n => (graphMayer f n : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ a
  obtain ⟨hr,_,hs,_⟩ := activityLaw hd hf
  rw [← graphMayer_eq_mayer hf] at hs
  have he : AnalyticOnNhd ℂ p.sum (ball 0 (radius f)) := by
    intro z hz
    obtain ⟨s,hzs,hsr⟩ := exists_between (mem_ball_zero_iff.mp hz)
    have hs' := (norm_nonneg _).trans_lt hzs
    let r : ℝ≥0 := ⟨s,hs'.le⟩
    have hv : (r : ENNReal) ≤ p.radius := by
      refine p.le_radius_of_summable ?_
      have hx : ‖(s:ℂ)‖ < radius f := by rw [Complex.norm_real,Real.norm_of_nonneg hs'.le]; exact hsr
      simpa only [p,a,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,
        Complex.norm_real,Real.norm_of_nonneg hs'.le] using! (hs (s:ℂ) hx).norm
    have h₁ := p.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr (show 0 < r from hs')).trans_le hv)
    apply h₁.analyticAt_of_mem
    rw [Metric.mem_eball,edist_zero_right]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < r from hzs)) hv
  have hm (z : ℂ) : p.sum z = ∑' n, a n * z^n :=
    FormalMultilinearSeries.ofScalars_sum_eq a z
  have heq : Set.EqOn p.sum P (ball 0 (radius f)) := by
    refine agree (convex_ball _ _).isPreconnected (mem_ball_self hr) he ha ?_
    filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT hr] with x hx hx'
    have ht := Real.exp_log (show 0 < x from hx)
    have hu := pressureSeries hd hf (Real.log x) (ht.le.trans hx'.2.le)
    rw [ht] at hu
    have hw := hp (Real.log x)
    rw [ht] at hw
    rw [hw,hm,← hu.tsum_eq,Complex.ofReal_tsum]
    simp only [a,Complex.ofReal_mul,Complex.ofReal_pow]
  intro z hz
  rw [← heq (mem_ball_zero_iff.mpr hz),hm]
  exact (hs z hz).hasSum

/-- Analytic continuation of the pressure to the plane cut at the negative activity edge. -/
theorem monotonePressure {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    ∃ P : ℂ → ℂ,
      AnalyticOnNhd ℂ P {z | z.im ≠ 0 ∨ -radius (thresholdGas τ) < z.re} ∧
      (∀ t : ℝ, P (Real.exp t) = (physicalPressure (thresholdGas τ) t : ℂ)) ∧
      ∀ z : ℂ, ‖z‖ < radius (thresholdGas τ) →
        HasSum (fun n => (graphMayer (thresholdGas τ) n : ℂ)*z^n) (P z) := by
  obtain ⟨P,ha,_,_,hp⟩ := branch ht
  exact ⟨P,ha,hp,graph_expansion (by decide) (thresholdTransform ht).1
    (ha.mono (cut_ball _)) hp⟩

end
end MayerRatios
