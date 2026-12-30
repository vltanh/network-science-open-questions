module

public import MayerRatios.SmoothDefs

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology MeasureTheory
open scoped Classical ContDiff
noncomputable section

private lemma unit_continuous :
    Continuous (fun f : BoundedContinuousFunction ℝ ℝ => ∫ x in Set.Icc (1:ℝ) 2, f x) := by
  have hi (f : BoundedContinuousFunction ℝ ℝ) :
      IntegrableOn f (Set.Icc (1:ℝ) 2) volume :=
    f.continuous.continuousOn.integrableOn_compact isCompact_Icc
  refine LipschitzWith.continuous (K := 1) (lipschitzWith_iff_dist_le_mul.mpr fun f g => ?_)
  have h : ∀ᵐ x ∂volume.restrict (Set.Icc (1:ℝ) 2), ‖f x - g x‖ ≤ ‖f-g‖ :=
    .of_forall ((f-g).norm_coe_le_norm)
  rw [dist_eq_norm,← integral_sub (hi f) (hi g),dist_eq_norm]
  simpa only [measureReal_restrict_apply_univ,Real.volume_real_Icc,
    show max ((2:ℝ)-1) 0 = 1 by norm_num,mul_one,NNReal.coe_one,one_mul] using
      norm_integral_le_of_norm_le_const (f := fun x => f x - g x) h

/-- The probability density and derivative conditions are closed. -/
theorem closed : IsClosed {u : Jets | Density u} := by
  refine isClosed_of_closure_subset fun u hu => ?_
  let l := 𝓝[{v : Jets | Density v}] u
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp hu
  have hv : ∀ᶠ v in l, Density v := self_mem_nhdsWithin
  have hc (n : ℕ) : Tendsto (fun v : Jets => v n) l (𝓝 (u n)) :=
    ((continuous_apply n).tendsto u).mono_left nhdsWithin_le_nhds
  have hc' (n : ℕ) := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hc n)
  have hs (n : ℕ) (x : ℝ) (hx : x ∉ Set.Icc (1:ℝ) 2) : u n x = 0 :=
    tendsto_nhds_unique_of_eventuallyEq ((hc' n).tendsto_at x) tendsto_const_nhds
      (hv.mono fun _ h => h.support n x hx)
  refine ⟨fun x => ?_,hs,?_,fun n x => ?_⟩
  · exact isClosed_Ici.mem_of_tendsto ((hc' 0).tendsto_at x) (hv.mono fun _ h => h.nonneg x)
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hs 0)]
    refine tendsto_nhds_unique_of_eventuallyEq ((unit_continuous.tendsto _).comp (hc 0))
      tendsto_const_nhds ?_
    filter_upwards [hv] with v h
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (h.support 0)).trans h.mass
  exact hasDerivAt_of_tendstoUniformly (hc' (n+1))
    (hv.mono fun _ h => h.slope n) ((hc' n).tendsto_at) x

/-- The zeroth coordinate is a smooth function. -/
theorem Density.smooth {u : Jets} (hu : Density u) : ContDiff ℝ ∞ (fun x => u 0 x) := by
  have h (n : ℕ) : iteratedDeriv n (u 0) = u n := by
    induction n with
    | zero => exact iteratedDeriv_zero
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun x => (hu.slope n x).deriv
  refine contDiff_of_differentiable_iteratedDeriv fun n _ => ?_
  rw [h]
  exact fun x => (hu.slope n x).differentiableAt

end
end MayerRatios.Sector.Smooth
