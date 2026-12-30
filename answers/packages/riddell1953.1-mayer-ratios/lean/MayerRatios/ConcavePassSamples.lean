module

public import MayerRatios.ConcavePassCells
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Mesh

variable {τ : Measure ℝ} {n i : ℕ} {t : ℝ}

def sample (g : ℝ → ℂ) (n i : ℕ) : ℝ → ℂ :=
  (cell n i).indicator (fun _ => g (point n i))

def steps (g : ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ range (n+1), sample g n i t

lemma steps_at (g : ℝ → ℂ) (hi : i ∈ range (n+1)) (ht : t ∈ cell n i) :
    steps g n t = g (point n i) := by
  rw [steps, sum_eq_single_of_mem i hi, sample, Set.indicator_of_mem ht]
  intro j _ hji
  apply Set.indicator_of_notMem
  intro hj
  rcases hji.lt_or_gt with h|h
  · exact (not_lt_of_ge ((point_mono n h).trans ht.1)) hj.2
  · exact (not_lt_of_ge ((point_mono n h).trans hj.1)) ht.2

lemma mesh_limit (u : ℝ) : Tendsto (fun n : ℕ => u/(n:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma steps_limit {g : ℝ → ℂ} (hg : Continuous g) (ht : t ∈ Set.Icc (1:ℝ) 2) :
    Tendsto (fun n => steps g n t) atTop (𝓝 (g t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := t)) ε hε
  filter_upwards [eventually_gt_atTop 0, (mesh_limit 1).eventually_lt_const hδ] with n hn hd
  obtain ⟨i, hi, hti⟩ := cover hn ht
  rw [steps_at g hi hti]
  exact he ((dist_point hti).trans hd)

lemma sample_integrable [IsFiniteMeasure τ] (g : ℝ → ℂ) (n i : ℕ) :
    Integrable (sample g n i) τ :=
  (integrable_const _).indicator measurableSet_Ico

lemma steps_integral [IsFiniteMeasure τ] (g : ℝ → ℂ) (n : ℕ) :
    ∫ t, steps g n t ∂τ =
      ∑ i ∈ range (n+1), (τ.real (cell n i):ℂ) * g (point n i) := by
  unfold steps
  rw [integral_finsetSum _ (fun i _ => sample_integrable g n i)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sample, integral_indicator (show MeasurableSet (cell n i) from measurableSet_Ico),
    setIntegral_const, Complex.real_smul]

lemma integral_limit (ht : Thresholds 1 τ) {g : ℝ → ℂ} (hg : Continuous g) :
    Tendsto (fun n => ∫ t, steps g n t ∂τ) atTop (𝓝 (∫ t, g t ∂τ)) := by
  have := ht.law
  have hb : ∀ᵐ t ∂τ, t ∈ Set.Icc (1:ℝ) 2 := by simpa only [mul_one] using ht.bounds
  obtain ⟨M, hM⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Set.Icc 1 2))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Eventually.of_forall fun n =>
      (integrable_finsetSum _ (fun i _ => sample_integrable g n i)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [hb] with t ht
    obtain ⟨i, hi, hti⟩ := cover hn ht
    rw [steps_at g hi hti]
    exact hM _ (point_mem hn hi)
  · exact integrable_const _
  · exact hb.mono fun _ h => steps_limit hg h

end Mesh

end
end MayerRatios.Concave
