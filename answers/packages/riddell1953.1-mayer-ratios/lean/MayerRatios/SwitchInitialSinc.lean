module

public import MayerRatios.SwitchDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Reference

variable {y v u : ℝ}

lemma sinc_mul (hy : 0 < y) : Real.sinc y * y = Real.sin y := by
  rw [Real.sinc_of_ne_zero hy.ne', div_mul_cancel₀ _ hy.ne']

lemma sin_slope (hy : 0 < y) (hp : y < Real.pi) : y * Real.cos y < Real.sin y := by
  let f := fun x : ℝ => Real.sin x - x * Real.cos x
  have hd (x : ℝ) : HasDerivAt f (x * Real.sin x) x := by
    have h := (Real.hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cos x))
    rwa [show Real.cos x - (1*Real.cos x + x*(-Real.sin x)) = x*Real.sin x by ring] at h
  have hm : StrictMonoOn f (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have h : 0 < f y := by
    simpa [f] using hm ⟨le_rfl, Real.pi_pos.le⟩ ⟨hy.le, hp.le⟩ hy
  exact sub_pos.mp h

lemma slope (hy : 0 < y) (hp : y < Real.pi) : 0 < Real.sinc y + c y := by
  rw [c, ← sub_eq_add_neg, sub_pos, Real.sinc_of_ne_zero hy.ne', lt_div_iff₀ hy, mul_comm]
  exact sin_slope hy hp

lemma sinc_falls : StrictAntiOn Real.sinc (Set.Icc 0 Real.pi) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) Real.continuous_sinc.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have he : Real.sinc =ᶠ[𝓝 x] fun t => Real.sin t / t :=
    (eventually_ne_nhds hx.1.ne').mono fun _ ht => Real.sinc_of_ne_zero ht
  have hd := ((Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx.1.ne').congr_of_eventuallyEq he
  rw [hd.deriv]
  exact div_neg_of_neg_of_pos (by linarith [sin_slope hx.1 hx.2]) (sq_pos_of_ne_zero hx.1.ne')

end Reference

end
end MayerRatios.Switch
