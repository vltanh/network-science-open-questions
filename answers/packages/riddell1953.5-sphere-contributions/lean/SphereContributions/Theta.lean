module

public import SphereContributions.Correction
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exact evaluation of the three-chain integral. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

open Filter Real

private theorem theta_inner (v : ℝ) (hv : 0 < v) :
    (∫ u : ℝ in Set.Ioi 0, (u*v+u+v)^(-(3/2:ℝ))) = 2/((1+v)*√v) := by
  let F (u : ℝ) := (-2/(1+v)) * (u*v+u+v)^(-(1/2:ℝ))
  have hd (u : ℝ) (hu : u ∈ Set.Ici 0) :
      HasDerivAt F ((u*v+u+v)^(-(3/2:ℝ))) u := by
    have hu' : 0 ≤ u := hu
    have h : 0 < u*v+u+v := by positivity
    have d : HasDerivAt (fun u => u*v+u+v) (1*v+1) u :=
      (((hasDerivAt_id' u).mul_const v).add (hasDerivAt_id' u)).add_const v
    have d' := (d.rpow_const (p := -(1/2:ℝ)) (.inl h.ne')).const_mul (-2/(1+v))
    rw [show -(1/2:ℝ)-1 = -(3/2:ℝ) by norm_num] at d'
    convert d' using 1
    field_simp
    ring
  have ht : Tendsto (fun u : ℝ => u*v+u+v) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    change u ≤ u*v+u+v
    nlinarith
  have he : Tendsto F atTop (nhds 0) := by
    simpa [F, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (show 0 < (1/2:ℝ) by norm_num)).comp ht).const_mul (-2/(1+v))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun u hu => by
    have hu' : 0 < u := hu
    positivity) he]
  simp only [F, zero_mul, zero_add, zero_sub, rpow_neg hv.le, ← sqrt_eq_rpow]
  field_simp

private theorem theta_outer :
    (∫ v : ℝ in Set.Ioi 0, 2/((1+v)*√v)) = 2*π := by
  let F (v : ℝ) := 4 * arctan (√v)
  have hc : ContinuousWithinAt F (Set.Ici 0) 0 :=
    (show Continuous F by unfold F; fun_prop).continuousWithinAt
  have hd (v : ℝ) (hv : v ∈ Set.Ioi 0) :
      HasDerivAt F (2/((1+v)*√v)) v := by
    have h : 0 < v := hv
    have d := (hasDerivAt_sqrt h.ne').arctan.const_mul 4
    rw [sq_sqrt h.le] at d
    convert d using 1
    field_simp
    ring
  have he : Tendsto F atTop (nhds (2*π)) := by
    have hh := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      tendsto_sqrt_atTop).const_mul 4
    rw [show 4 * (π/2) = 2*π by ring] at hh
    exact hh
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd (fun v hv => by
    have hv' : 0 < v := hv
    positivity) he]
  simp [F]

/-- The projective integral on the positive quadrant is exactly 2π. -/
theorem theta_evaluation : thetaIntegral = 2*π := by
  rw [← theta_outer]
  exact setIntegral_congr_fun measurableSet_Ioi (fun v hv => theta_inner v hv)

/-- After the endpoint and parallel-path symmetries the leading coefficient is 125/27. -/
theorem theta_coefficient :
    ((5/3:ℝ)*√(10/π))^2 * thetaIntegral / (2 * (Nat.factorial 3 : ℝ)) = 125/27 := by
  rw [theta_evaluation, mul_pow, sq_sqrt (by positivity)]
  norm_num [Nat.factorial]
  field_simp
  ring

end

end SphereContributions
