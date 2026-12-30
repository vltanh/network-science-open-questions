module

public import MayerRatios.FrontCapVolume

@[expose] public section

namespace MayerRatios.Front

open MeasureTheory
open scoped Classical
noncomputable section

/-- Large Taylor sections force a positive density of zeros near the negative edge. -/
theorem sectionTest {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ t K : ℝ, radius f < t ∧ 0 < K ∧ ∀ N : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ A : Set (Space d), MeasurableSet A → 0 < volume.real A →
        K * volume.real A ≤ headSum f A t N →
        zerosAtLeast (gasSum f A) (Metric.ball (-(radius f : ℂ)) ε) (c*volume.real A) := by
  have hr : 0 < radius f := inv_pos.mpr (mul_pos hf.pos (Real.exp_pos _))
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min (half_pos hr) (show 0 < ε/4 by positivity))
  let a := radius f - u
  have ha : 0 ≤ a := sub_nonneg.mpr ((lt_min_iff.mp hu').1.le.trans (half_le_self hr.le))
  have ha' : a+u = radius f := sub_add_cancel _ _
  have hp := Cap.rate_pos hf ha hu
  refine ⟨a+5*u/4, 36*Cap.rate f a u+1, by linarith, by positivity, fun N =>
    ⟨(Cap.factorCost N)⁻¹, inv_pos.mpr (Cap.cost_pos N), fun A hA hV hb => ?_⟩⟩
  exact Cap.count hd hf hA hV ha hu ha' (by linarith [(lt_min_iff.mp hu').2]) hb

end
end MayerRatios.Front
