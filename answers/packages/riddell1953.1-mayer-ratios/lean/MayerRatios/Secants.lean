module

public import MayerRatios.Thermodynamics

/-! Subgradient control using a pressure expansion on proportional intervals. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem log_above {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  have hp : 0 < 1 + u := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hp]
  nlinarith [show 0 ≤ u^3 by positivity]

private theorem log_below {u : ℝ} (hu : u ≤ 1 / 2) :
    -(u + 2 * u ^ 2) ≤ Real.log (1 - u) := by
  have hp : 0 < 1 - u := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg u)]

/-- Quantitative estimate at the centre and the two ends of an interval.
Here f denotes pressure divided by maximal number density. -/
theorem secant_bound {f : ℝ → ℝ} {t r u e c : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hs : u ≤ 1 / 2) (support : ∀ s, f t + (s - t) * r ≤ f s)
    (middle : c - e ≤ f t - t + 3 * Real.log t)
    (plus : f ((1 + u) * t) - (1 + u) * t + 3 * Real.log ((1 + u) * t) ≤ c + e)
    (minus : f ((1 - u) * t) - (1 - u) * t + 3 * Real.log ((1 - u) * t) ≤ c + e) :
    u * |t * (1 - r) - 3| ≤ 6 * u ^ 2 + 2 * e := by
  rw [Real.log_mul (by positivity) ht.ne'] at plus
  rw [Real.log_mul (by linarith) ht.ne'] at minus
  rw [← abs_of_pos hu, ← abs_mul, abs_le, abs_of_pos hu]
  constructor
  · linarith [support ((1 + u) * t), log_above hu.le, sq_nonneg u]
  · linarith [support ((1 - u) * t), log_below hs]

/-- The same leading correction holds for every choice of support slope. -/
theorem density_limit {f r : ℝ → ℝ} {c : ℝ}
    (hp : Tendsto (fun t => f t - t + 3 * Real.log t) atTop (𝓝 c))
    (support : ∀ᶠ t in atTop, ∀ s, f t + (s - t) * r t ≤ f s) :
    Tendsto (fun t => t * (1 - r t)) atTop (𝓝 3) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let u := min (δ / 10) (1 / 4)
  have hu : 0 < u := lt_min (by positivity) (by norm_num)
  have hs : u ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have huδ : 8 * u < δ := by linarith [show u ≤ δ / 10 from min_le_left _ _]
  have h₁ := hp.eventually (lt_mem_nhds (show c - u^2 < c by nlinarith))
  have h₂ := hp.eventually (gt_mem_nhds (show c < c + u^2 by nlinarith))
  have hp₁ : Tendsto (fun t : ℝ => (1 + u) * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hp₂ : Tendsto (fun t : ℝ => (1 - u) * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith)
  filter_upwards [support, h₁, hp₁.eventually h₂, hp₂.eventually h₂,
    eventually_gt_atTop 0] with t h ht₁ ht₂ ht₃ ht
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_left _ hu.le
  have hb := secant_bound (c := c) (e := u^2) ht hu hs h
    (le_of_lt ht₁) (le_of_lt ht₂) (le_of_lt ht₃)
  linarith [mul_lt_mul_of_pos_left huδ hu]

end

end MayerRatios
