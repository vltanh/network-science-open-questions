module

public import MayerRatios.SmoothPairScale

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology Finset MeasureTheory
open scoped Classical ContDiff
noncomputable section

namespace Pair

variable {u v : Jets} {h : ℝ}

lemma integrable (hu : Density u) : Integrable (fun x => u 0 x) :=
  (u 0).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc (hu.support 0))

lemma mixture {w : Jets} (hu : Density u) (hv : Density v) (hw : Density w)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Density ((1+a+b)⁻¹ • (u + a • v + b • w)) := by
  constructor
  · intro x
    change 0 ≤ (1+a+b)⁻¹ * (u 0 x + a * v 0 x + b * w 0 x)
    exact mul_nonneg (by positivity)
      (add_nonneg (add_nonneg (hu.nonneg x) (mul_nonneg ha.le (hv.nonneg x)))
        (mul_nonneg hb.le (hw.nonneg x)))
  · intro n x hx
    change (1+a+b)⁻¹ * (u n x + a * v n x + b * w n x) = 0
    simp only [hu.support n x hx,hv.support n x hx,hw.support n x hx,mul_zero,add_zero]
  · change (∫ x, (1+a+b)⁻¹ * (u 0 x + a * v 0 x + b * w 0 x)) = 1
    have hi : Integrable (fun x => u 0 x + a * v 0 x) :=
      (integrable hu).add ((integrable hv).const_mul a)
    rw [integral_const_mul,integral_add hi ((integrable hw).const_mul b),
      integral_add (integrable hu) ((integrable hv).const_mul a),
      integral_const_mul,integral_const_mul,hu.mass,hv.mass,hw.mass,mul_one,mul_one,
      inv_mul_cancel₀ (by positivity)]
  · intro n x
    exact (((hu.slope n x).add ((hv.slope n x).const_mul a)).add
      ((hw.slope n x).const_mul b)).const_mul (1+a+b)⁻¹

lemma pair_density (hu : Density u) (hv : Density v) (hh : 0 < h) (hw : h < 1/2) :
    ∀ᶠ X : ℝ in atTop, Density (addPair u v h X) := by
  filter_upwards [eventually_ge_atTop 2] with X hx
  have hx' : 0 < X^2 := by nlinarith
  have hX : 1/X^2 ≤ 1/2 := (div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by nlinarith : 2 ≤ X^2))
  have ha := (rescaled hv (c := 1+h) (by linarith) hx' (by linarith)).1
  have hb := (rescaled hv (c := 1) le_rfl hx' (by linarith)).1
  exact mixture hu ha hb (Peaks.tiny_pos _ _) (Peaks.tiny_pos _ _)

end Pair

end
end MayerRatios.Sector.Smooth
