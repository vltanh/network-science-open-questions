module

public import CliqueSubdivisions.ForestUpperSum

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Forest

open Real

theorem high_remote (ζ : ℕ → ℝ) (hζ : ∀ᶠ n in atTop, 0 < ζ n)
    (hz : Tendsto ζ atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3) atTop atTop) :
    Tendsto (fun n => ∑ m ∈ Finset.range (n.choose 2+1),
      if 49*ζ n/100 ≤ radius (parameter (ζ n)/n) m ∧
          ¬ Central (ζ n) (radius (parameter (ζ n)/n) m)
        then strip n m (parameter (ζ n)/n) 0 else 0) atTop (𝓝 0) := by
  have hlo : Tendsto (fun n : ℕ => 51200*(2415919104*exp 3) / √(n*ζ n^3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hg)
  have hhi : Tendsto (fun n : ℕ => 36*exp 3 * (Nat.factorial 6:ℝ) * 5120000^6 / n)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := hlo.add hhi
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, hζ] with n hn hz'
    have hw := div_pos (parameter_pos hz') (Nat.cast_pos.mpr hn : (0:ℝ) < n)
    refine sum_nonneg fun m _ => ?_
    split
    · refine sum_nonneg fun S _ => ?_
      split
      · exact mul_nonneg (weight_pos hw S) (exp_pos _).le
      · exact le_rfl
    · exact le_rfl
  · filter_upwards [eventually_gt_atTop 0, hζ,
      hz.eventually_lt_const (by norm_num : (0:ℝ) < 1/10000), hg.eventually (eventually_ge_atTop 64)]
      with n hn hz₀ hs h
    exact high_remote_le hn ⟨hz₀,hs.le⟩ h

end CliqueSubdivisions.Forest
