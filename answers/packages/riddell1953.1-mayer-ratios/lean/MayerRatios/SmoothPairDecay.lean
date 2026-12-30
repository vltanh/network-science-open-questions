module

public import MayerRatios.SmoothPairMixture

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology Finset MeasureTheory
open scoped Classical ContDiff
noncomputable section

namespace Pair

variable {h : ℝ}

lemma decay (hh : 0 < h) (n : ℕ) :
    Tendsto (fun X => Peaks.tiny h X * (X^2)^(n+1)) atTop (𝓝 0) := by
  have he := (isLittleO_pow_exp_pos_mul_atTop (2*(n+1)) (half_pos hh)).tendsto_div_nhds_zero
  refine he.congr fun X => ?_
  rw [Peaks.tiny,neg_mul,Real.exp_neg,div_eq_mul_inv,pow_mul,mul_comm]

lemma peak_limit (v : Jets) (c : ℝ) (hh : 0 < h) :
    Tendsto (fun X => Peaks.tiny h X • rescale v c (X^2)) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun n => ?_
  have ht := (decay hh n).mul_const ‖v n‖
  rw [zero_mul] at ht
  refine squeeze_zero_norm (fun X => ?_) ht
  change ‖Peaks.tiny h X • ((X^2)^(n+1) •
    (v n).compContinuous ⟨fun x => 1+X^2*(x-c),by fun_prop⟩)‖ ≤ _
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (Peaks.tiny_pos _ _).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ (X^2)^(n+1)),← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((v n).norm_compContinuous_le _)
    (mul_nonneg (Peaks.tiny_pos _ _).le (by positivity))

lemma add_limit (u v : Jets) (hh : 0 < h) :
    Tendsto (addPair u v h) atTop (𝓝 u) := by
  have hh' : 0 < 3*h := by positivity
  have ht : Tendsto (Peaks.total h) atTop (𝓝 1) := by
    simpa only [add_zero] using!
      (((Peaks.tiny_limit hh).const_add 1).add (Peaks.tiny_limit hh'))
  have hs := ((peak_limit v (1+h) hh).const_add u).add (peak_limit v 1 hh')
  simpa only [inv_one,one_smul,add_zero] using! (ht.inv₀ one_ne_zero).smul hs

end Pair

/-- Adding the exponentially small peaks preserves all derivative limits. -/
theorem nearDensity {u v : Jets} (hu : Density u) (hv : Density v)
    {h : ℝ} (hh : 0 < h) (hw : h < 1/2) :
    Tendsto (addPair u v h) atTop (𝓝 u) ∧
    ∀ᶠ X : ℝ in atTop, Density (addPair u v h X) := by
  exact ⟨Pair.add_limit u v hh,Pair.pair_density hu hv hh hw⟩

end
end MayerRatios.Sector.Smooth
