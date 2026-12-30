module

public import MayerRatios.RodsSlopeCells
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Cumulative

open Concave

variable {τ : Measure ℝ} {m : ℕ}

lemma indicator_limit (x t : ℝ) :
    Tendsto (fun ε : ℝ => (Set.Iic (x-ε)).indicator 1 t) (𝓝[>] 0)
      (𝓝 ((Set.Iio x).indicator (1 : ℝ → ℝ) t)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : t < x
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr h))] with ε hε
    have hs : t ∈ Set.Iic (x-ε) := by
      have : ε < x-t := hε
      exact Set.mem_Iic.mpr (by linarith)
    rw [Set.indicator_of_mem (Set.mem_Iio.mpr h), Set.indicator_of_mem hs]
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hs : t ∉ Set.Iic (x-ε) := by
      have : 0 < ε := hε
      exact not_le.mpr (by linarith)
    rw [Set.indicator_of_notMem (show t ∉ Set.Iio x from h), Set.indicator_of_notMem hs]

lemma left_limit [IsFiniteMeasure τ] (x : ℝ) :
    Tendsto (fun ε => allowed τ (x-ε)) (𝓝[>] 0) (𝓝 (τ.real (Set.Iio x))) := by
  simp only [allowed, ← integral_indicator_one measurableSet_Iic,
    ← integral_indicator_one measurableSet_Iio]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun _ =>
      ((integrable_const _).indicator measurableSet_Iic).aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards with t
    simp only [Set.indicator]
    split <;> simp
  · exact integrable_const _
  · exact Eventually.of_forall (indicator_limit x)

lemma midpoint [IsFiniteMeasure τ] (hc : LogGaps τ) (x h : ℝ) (hh : 0 < h) :
    τ.real (Set.Iio x) * τ.real (Set.Iio (x+2*h)) ≤ τ.real (Set.Iio (x+h))^2 := by
  refine le_of_tendsto_of_tendsto
    ((left_limit x).mul (left_limit (x+2*h))) ((left_limit (x+h)).pow 2) ?_
  filter_upwards with ε
  rw [show x+2*h-ε = x-ε+2*h by ring, show x+h-ε = x-ε+h by ring]
  exact hc (x-ε) h hh

lemma adjacent (ht : Thresholds 1 τ) (hc : LogGaps τ) (hm : 0 < m) (i : ℕ) :
    cumulative (Mesh.weight τ 0 m) i * cumulative (Mesh.weight τ 0 m) (i+1+1) ≤
      cumulative (Mesh.weight τ 0 m) (i+1)^2 := by
  have := ht.law
  simp only [value ht hm]
  rw [Mesh.point_succ m (i+1+1), Mesh.point_succ m (i+1)]
  rw [show Mesh.point m (i+1) + 1/(m:ℝ) + 1/(m:ℝ) =
      Mesh.point m (i+1) + 2*(1/(m:ℝ)) by ring]
  exact midpoint hc (Mesh.point m (i+1)) (1/(m:ℝ)) (by positivity)

end Cumulative

end
end MayerRatios.Rods
