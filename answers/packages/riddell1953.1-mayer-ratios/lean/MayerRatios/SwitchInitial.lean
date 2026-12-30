module

public import MayerRatios.SwitchInitialFrequency

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b : ℝ} {w : ℂ}

/-- Sinc controls the derivative at the fixed roots. -/
theorem sincSlope (hy : 0 < y) (hp : y < Real.pi) :
    0 < Real.sinc y + c y ∧ ∀ v : ℝ, 0 ≤ v → v < y → Real.sinc y < Real.sinc v := by
  refine ⟨Reference.slope hy hp, ?_⟩
  intro v hv h
  exact Reference.sinc_falls ⟨hv, h.le.trans hp.le⟩ ⟨hy.le, hp.le⟩ h

/-- The reference equation has no roots in the open right half-plane. -/
theorem initial (hy : 0 < y) (hp : y < Real.pi) : ¬ ahead y 0 := by
  rintro ⟨w, hw, hu⟩
  obtain ⟨hr, hi⟩ := Reference.root_parts hw
  have hv := Reference.frequency hy hp hu hr hi
  have hc := Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg w.im, hv.trans hp.le⟩ ⟨hy.le, hp.le⟩ hv
  have he : Real.exp (-w.re) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  have ht := mul_pos (sincSlope hy hp).1 (sub_pos.mpr he)
  have hk := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-w.re))
    (Reference.sinc_positive hy hp).le
  have hq := mul_le_mul_of_nonneg_left hc (Real.exp_pos (-w.re)).le
  unfold c at ht hr
  linarith only [hr, ht, hk, hq]

end
end MayerRatios.Switch
