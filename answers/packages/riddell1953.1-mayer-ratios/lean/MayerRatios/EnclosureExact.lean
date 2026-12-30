module

public import MayerRatios.EnclosureExactTail

@[expose] public section

namespace MayerRatios

open Filter Topology Counts
open scoped Classical
noncomputable section

/-- Deletion turns an interval large deviation principle into an exact count limit. -/
theorem exactCounts {Q : ℕ → ℕ → ℝ} (hq : ∀ j n, 0 ≤ Q j n)
    (hzero : ∀ j, 0 < Q j 0)
    {a t : ℕ → ℝ} (ha : Tendsto a atTop atTop) (ht : Tendsto t atTop atTop)
    {B : ℝ} (hb : 0 < B) (hd : ∀ᶠ j in atTop, ∀ n : ℕ, (n+1:ℝ)*Q j (n+1) ≤ B*a j*Q j n)
    (h : Counts.largeDeviations Q a t) {N : ℕ → ℕ} {y : ℝ} (hy : 0 < y)
    (hn : Tendsto (fun j => Counts.shortfall (a j) (t j) (N j)) atTop (𝓝 y)) :
    (∀ᶠ j in atTop, 0 < Q j (N j)) ∧
    Tendsto (fun j => Real.log (Q j (N j) * Real.exp (t j) ^ (N j) /
      Counts.grand (Q j) (t j)) / a j) atTop (𝓝 (-Counts.cost y)) := by
  have hap := ha.eventually (eventually_gt_atTop 0)
  have hw : ∀ᶠ j in atTop, Weights (Q j) := by
    filter_upwards [hap,hd] with j haj hdj
    exact Deletion.weights (hq j) (hzero j) haj hb hdj
  have hp : ∀ᶠ j in atTop, 0 < prob (Q j) (t j) (N j) := by
    filter_upwards [Deletion.lower hw ha ht hd h hy hn (lt_add_one (cost y))] with j hj
    exact (Real.exp_pos _).trans hj
  refine ⟨?_,?_⟩
  · filter_upwards [hp] with j hj
    apply (hq j (N j)).lt_of_ne
    intro hz
    simp [prob,← hz] at hj
  change Tendsto (fun j => Real.log (prob (Q j) (t j) (N j)) / a j) atTop (𝓝 (-cost y))
  refine tendsto_order.mpr ⟨fun b hb' => ?_,fun b hb' => ?_⟩
  · have hc : cost y < -b := by linarith only [hb']
    filter_upwards [hp,hap,Deletion.lower hw ha ht hd h hy hn hc] with j hpj haj hj
    rw [lt_div_iff₀ haj,Real.lt_log_iff_exp_lt hpj,mul_comm]
    rwa [neg_mul_neg] at hj
  · have hc : -b < cost y := by linarith only [hb']
    filter_upwards [hp,hap,Deletion.upper hw ha h hy hn hc] with j hpj haj hj
    rw [div_lt_iff₀ haj,Real.log_lt_iff_lt_exp hpj,mul_comm]
    rwa [neg_mul_neg] at hj

end
end MayerRatios
