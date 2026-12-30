module

public import MayerRatios.ThresholdLawGap
public import MayerRatios.BarrierFluid

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open MayerRatios.Barrier.Interval Threshold

/-- The distribution of thresholds mixes the shifted exponential tails. -/
lemma average_transform (κ : Fluid) {s : ℂ} (hs : 0 < s.re) :
    omegaGap κ.f s = κ.β s / s := by
  let := κ.law.law
  let w := fun y t : ℝ => if t ≤ y then Complex.exp (-s*y) else 0
  have he (y : ℝ) (hy : 0 ≤ y) : (∫ t, w y t ∂κ.τ) =
      Complex.exp (-s*y) * ((1 - κ.f (fun _ => y) : ℝ) : ℂ) := by
    change (∫ t, (Set.Iic y).indicator (fun _ => Complex.exp (-s*y)) t ∂κ.τ) = _
    rw [integral_indicator measurableSet_Iic,setIntegral_const,Complex.real_smul,
      κ.interaction,thresholdGas,abs_of_nonneg hy,sub_sub_cancel,mul_comm]
  have hi : IntegrableOn (fun y : ℝ => Complex.exp (-s*y)) (Set.Ici 0) :=
    (integrable_indicator_iff measurableSet_Ici).mp (tail_integrable hs _)
  have hw : Integrable (Function.uncurry w) ((volume.restrict (Set.Ici 0)).prod κ.τ) :=
    (Integrable.comp_fst hi κ.τ).indicator (measurableSet_le measurable_snd measurable_fst)
  rw [omega_integral,← setIntegral_congr_fun measurableSet_Ici he,
    integral_integral_swap hw,κ.numerator,F,← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [κ.law.bounds] with t ht
  change (∫ y in Set.Ici 0, tailExp s t y) = _
  rw [tailExp,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr (zero_le_one.trans ht.1)),
    mul_comm (t:ℂ),← integral_indicator measurableSet_Ici]
  exact tail_integral hs _

/-- Laplace transform of the interval partition function from its gap integral. -/
theorem law_laplace (κ : Fluid) : Repulsive κ.f ∧ κ.Laplace := by
  have hf : Nearest κ.f := κ.interaction ▸ nearest_threshold κ.law
  refine ⟨hf.toRepulsive,fun z => ⟨continuous_partition hf.toRepulsive z,fun s hs =>
    ⟨integrable_partition hf.toRepulsive hs,?_⟩⟩⟩
  have hs' := lt_of_le_of_lt (norm_nonneg z) hs
  have hn : s ≠ 0 := fun he => by simp [he] at hs'
  have he : s^2 * (1 - z*(κ.β s/s)) = s * κ.H z s := by
    unfold Fluid.H
    field_simp
  change (∫ L in Set.Ici 0, damped κ.f s z L) = _
  rw [partition_laplace hf hs,average_transform κ hs',← he,div_eq_mul_inv z,mul_inv]
  ring

end
end MayerRatios.Barrier
