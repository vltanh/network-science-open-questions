module

public import Entrance.ForwardCollision

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace Entrance

namespace Forward

theorem sortedContinuous (k : ℕ) : Continuous (sorted (n := k)) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hc : Continuous (fun y : Fin k → ℝ => ∑ i, (y i-z i)^2) :=
    continuous_finsetSum _ (fun i _ => ((continuous_apply i).sub continuous_const).pow 2)
  have hs : Tendsto (fun y : Fin k → ℝ => (∑ i, (y i-z i)^2)) (𝓝 z) (𝓝 0) := by
    simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero] using
      (hc.continuousAt (x := z)).tendsto
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs.eventually_lt_const (pow_pos hε 2)] with y hy
  have h := Real.sqrt_lt_sqrt (sq_nonneg _) ((sorted_contraction y z).trans_lt hy)
  rwa [Real.sqrt_sq dist_nonneg,Real.sqrt_sq hε.le] at h

theorem sortedSquare {n : ℕ} (z : Fin n → ℝ) : ‖sorted z‖^2 = ∑ i, z i^2 := by
  rw [mass_square _ n]
  · simp only [sorted_apply]
    exact rank_square z le_rfl
  intro i hi
  rw [sorted_apply,ranked,dite_eq_right (not_lt.mpr hi)]

/-- Sorting controls the mass error of the increments. See `lem:sorting`. -/
theorem sortCost {n : ℕ} (z a : Fin n → ℝ) (T : ℝ) (k : ℕ)
    (hz : ∀ i, 0 < z i) (ha : ∀ i, 0 < a i) (hT : 0 < T) (hk : 0 < k) :
    dist (sorted z) (sample T k (work z a)) ^ 2 ≤
      missed z a T + 2 * collisions z a T k := by
  linarith only [sort_cost_strong hz ha hT hk,collision_nonneg hz a T k]

end Forward

end Entrance
