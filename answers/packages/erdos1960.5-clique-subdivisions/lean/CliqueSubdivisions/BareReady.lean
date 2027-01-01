module

public import CliqueSubdivisions.BareReadyScale
public import CliqueSubdivisions.BareReadyPoisson

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

theorem ready_prob (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) (hp : TightProfiles w z) :
    Tendsto (fun n => prob (w n)
      (fun S => ¬ready (cap n (z n)) (work (cap n (z n))) S)) atTop (𝓝 0) := by
  have hb := band_eventually hz hs hg
  have hm := (hs.const_mul (96 * 4^128)).add ((full_histogram z w hz hs hw).const_mul 2)
  rw [mul_zero, mul_zero, add_zero] at hm
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hw, hb] with n h b
    exact ha.trans_le (prob_nonneg (h.law b).nonneg _)
  intro ε he
  obtain ⟨C, _, hC⟩ := hp (ε/2) (half_pos he)
  have ht : Tendsto (fun n => C / Real.sqrt (n*z n^3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hg)
  filter_upwards [hw, hb, hC, hm.eventually_lt_const (half_pos he),
    hs.eventually_le_const (by positivity : (0:ℝ) < 1/(2*2^128)),
    ht.eventually_le_const (by norm_num : (0:ℝ) < 1/24),
    (cap_grows hg).eventually (eventually_ge_atTop 8),
    hg.eventually (eventually_ge_atTop 1)] with n h b hc hu hz' hη hB h₁
  have hq := (graph_moment_tail b.count b.pos hz' (w n)).trans_lt hu
  refine lt_of_le_of_lt ?_ ((add_lt_add_of_le_of_lt hc hq).trans_eq (add_halves ε))
  refine prob_add (h.law b).nonneg fun S hf ha => ?_
  by_contra ht'
  exact hf (ready_of_profile b.center h₁ hB hη (not_not.mp ha) (le_of_not_gt ht'))

end Bare
end CliqueSubdivisions
