module

public import MayerRatios.SoftBoundsBase
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace MayerRatios.Soft.Bounds

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {M q : ℝ}

open Metric

private lemma integral_deriv {F : ℂ → ℝ → ℂ}
    (hi : ∀ s, IntegrableOn (F s) (Set.Icc (0:ℝ) 6))
    (hd : ∀ y ∈ Set.Icc (0:ℝ) 6, Differentiable ℂ (fun s => F s y))
    (hb : ∀ M : ℝ, ∃ C : ℝ, ∀ s : ℂ, ‖s‖ ≤ M →
      ∀ y ∈ Set.Icc (0:ℝ) 6, ‖F s y‖ ≤ C) :
    Differentiable ℂ (fun s => ∫ y in Set.Icc (0:ℝ) 6, F s y) := by
  intro s
  obtain ⟨C,hC⟩ := hb (‖s‖ + 2)
  let D := fun (w : ℂ) (y : ℝ) => deriv (fun z => F z y) w
  have hm : AEStronglyMeasurable (D s) (volume.restrict (Set.Icc (0:ℝ) 6)) := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ))
      (f := fun t y => t⁻¹ • (F (s+t) y - F s y)) ?_ ?_
    · intro t
      exact ((hi (s+t)).aestronglyMeasurable.sub (hi s).aestronglyMeasurable).const_smul t⁻¹
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (hd y hy s).hasDerivAt.tendsto_slope_zero
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C) (ball_mem_nhds s zero_lt_one)
    (.of_forall fun w => (hi w).aestronglyMeasurable) (hi s) hm ?_
    (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    intro w hw
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      (hd y hy).diffContOnCl (C := C) ?_).trans_eq (div_one C)
    intro z hz
    refine hC z ?_ y hy
    rw [mem_sphere,dist_eq_norm] at hz
    rw [mem_ball,dist_eq_norm] at hw
    linarith only [norm_le_norm_sub_add z w,norm_le_norm_sub_add w s,hz,hw]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact fun w _ => (hd y hy w).hasDerivAt

lemma integrate_term (hf : Law f) (hp : State f p) (n : ℕ)
    (hd : ∀ y ∈ Set.Icc (0:ℝ) 6, Differentiable ℂ (fun s => term f s n p y)) :
    Differentiable ℂ (fun s => corr f s n p) := by
  simp only [value]
  refine integral_deriv (fun s => term_int hf hp s n) hd ?_
  intro M
  obtain ⟨C,hC⟩ := disk hf n M
  exact ⟨C,hC p hp⟩

lemma value_real {n : ℕ} {r : ℝ} (hf : Law f) (hp : State f p)
    (h : ∀ y ∈ Set.Icc (0:ℝ) 6, (term f r n p y).im = 0) :
    (corr f r n p).im = 0 := by
  rw [value,← RCLike.im_to_complex,← integral_im (term_int hf hp r n)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact h y hy

end
end MayerRatios.Soft.Bounds
