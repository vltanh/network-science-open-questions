module

public import ReceiverTest.PluginDegree
public import ReceiverTest.PluginDerivative
public import ReceiverTest.ProjectedLimits

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest
namespace LargeDegree

variable {x : Odds} {b : ℕ → ℝ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]

lemma joint_control (hc : comparable x b) (hl : coupled x b P)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop atTop)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, (P (k i)).real {ω |
      δ * Real.sqrt (k i) < |(k i:ℝ) * (phi (sampleDegree ω.1) - phi (degree x (k i)))| ∨
      δ * Real.sqrt (k i) < |Real.sqrt (k i) * Real.sqrt (projectedVariance (sampleDegree ω.1)) -
        Real.sqrt (k i) * Real.sqrt 2|} < ε := by
  obtain ⟨C,hC,hcomp⟩ := degreeComparison x b P hc hl
  have hn : Tendsto (fun i => (k i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hs := Real.tendsto_sqrt_atTop.comp hn
  have hr : Tendsto (fun i => rate C (degree x (k i)) (k i)) atTop (𝓝 0) := by
    simpa [rate, Function.comp_def] using
      ((hd.const_div_atTop 1).add (hs.const_div_atTop (2*C))).const_mul (36*C^2)
  have hp := (hd.const_div_atTop (2*C)).eventually (gt_mem_nhds hε)
  have hvar := projectedLimits.2.2.1.sqrt
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hvar) δ hδ)
  filter_upwards [hp, hr.eventually (gt_mem_nhds hδ), hk.eventually hcomp,
    hk.eventually (eventually_gt_atTop 0), hs.eventually (eventually_ge_atTop (2*C)),
    hd.eventually (eventually_ge_atTop (2*C)), hd.eventually (eventually_ge_atTop (M*(2*C)))]
    with i hprob hrate he hn' hs' hd' hm
  have hdp := degree_pos hc hn'
  have hC' := factor_one hdp hC he.1 he.2.1
  have hn₀ : 0 < (k i:ℝ) := by exact_mod_cast hn'
  apply lt_of_le_of_lt _ ((large_event hl hdp hn' he.2.1).trans_lt hprob)
  refine measureReal_mono ?_
  intro ω hω
  by_contra hnω
  have hy : |sampleDegree ω.1 - expectedDegree (P (k i))| ≤
      degree x (k i) / Real.sqrt (k i) := le_of_not_gt hnω
  obtain ⟨hy',hcenter⟩ := typical_bound hC' hn₀ hs' hd' he.1 he.2.2 hy
  have hm' : M ≤ sampleDegree ω.1 :=
    ((le_div_iff₀ (by positivity : 0 < 2*C)).mpr hm).trans hy'
  have hscale : |Real.sqrt (projectedVariance (sampleDegree ω.1)) - Real.sqrt 2| < δ := by
    simpa only [Real.dist_eq] using hM _ hm'
  rcases hω with hω|hω
  · apply hω.not_ge
    rw [mul_comm δ]
    exact hcenter.trans (mul_le_mul_of_nonneg_left hrate.le (Real.sqrt_nonneg _))
  · apply hω.not_ge
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm δ]
    exact mul_le_mul_of_nonneg_left hscale.le (Real.sqrt_nonneg _)

end LargeDegree

/-- Estimating a divergent degree preserves the Poisson centering and projected scale
up to errors negligible relative to the square root of the order. -/
theorem pluginLarge (x : Odds) (b : ℕ → ℝ) (P : Rows)
    [∀ n, IsProbabilityMeasure (P n)] (hc : comparable x b) (hl : coupled x b P)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => degree x (k i)) atTop atTop) :
    let s := fun i => Real.sqrt (k i)
    let Q := fun i => P (k i)
    negligible Q s (fun i ω => k i * (phi (sampleDegree ω.1) - phi (degree x (k i)))) ∧
    negligible Q s (fun i ω => Real.sqrt (k i) * Real.sqrt (projectedVariance (sampleDegree ω.1)) -
      s i * Real.sqrt 2) := by
  constructor
  · intro δ hδ ε hε
    filter_upwards [LargeDegree.joint_control hc hl k hk hd hδ hε] with i hi
    exact lt_of_le_of_lt (measureReal_mono (fun _ h => Or.inl h)) hi
  · intro δ hδ ε hε
    filter_upwards [LargeDegree.joint_control hc hl k hk hd hδ hε] with i hi
    exact lt_of_le_of_lt (measureReal_mono (fun _ h => Or.inr h)) hi

end ReceiverTest
