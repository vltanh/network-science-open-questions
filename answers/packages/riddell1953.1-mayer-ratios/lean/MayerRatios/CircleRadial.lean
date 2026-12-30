module

public import MayerRatios.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace MayerRatios.Continuation

open MeasureTheory

/-- Differentiation of a radial integral on a star-shaped open set. -/
theorem radial {F : ℂ → ℂ} {D : Set ℂ} (ho : IsOpen D)
    (hs : ∀ x ∈ D, ∀ s ∈ Set.Icc (0:ℝ) 1, (s:ℂ)*x ∈ D)
    (hf : ∀ x ∈ D, DifferentiableAt ℂ F x) {z : ℂ} (hz : z ∈ D) :
    DifferentiableAt ℂ (fun y => ∫ s in Set.Icc (0:ℝ) 1, F ((s:ℂ)*y)) z := by
  have hu : DifferentiableOn ℂ F D := fun x hx => (hf x hx).differentiableWithinAt
  have hm : Continuous (fun p : ℂ × ℝ => (p.2:ℂ)*p.1) := by fun_prop
  have hmap : Set.MapsTo (fun p : ℂ × ℝ => (p.2:ℂ)*p.1) (D ×ˢ Set.Icc (0:ℝ) 1) D :=
    fun p hp => hs p.1 hp.1 p.2 hp.2
  have hd (x : ℂ) (hx : x ∈ D) (s : ℝ) (hs' : s ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun y => F ((s:ℂ)*y)) (deriv F ((s:ℂ)*x) * (s:ℂ)) x :=
    (hf _ (hs x hx s hs')).hasDerivAt.comp x (hasDerivAt_const_mul (s:ℂ))
  have hc : ContinuousOn (fun p : ℂ × ℝ => deriv F ((p.2:ℂ)*p.1) * (p.2:ℂ))
      (D ×ˢ Set.Icc (0:ℝ) 1) :=
    ((hu.deriv ho).continuousOn.comp hm.continuousOn hmap).mul (by fun_prop)
  refine (hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ) (μ := volume)
    (F := fun (x : ℂ) (s : ℝ) => F ((s:ℂ)*x)) (ho.mem_nhds hz)
    (s := Set.Icc (0:ℝ) 1) isCompact_Icc measurableSet_Icc isCompact_Icc.measure_ne_top
    (Set.Subset.refl _) (hu.continuousOn.comp hm.continuousOn hmap)
    (fun s hs' x hx => (hd x hx s hs').differentiableAt.differentiableWithinAt) ?_).differentiableAt
  exact ((ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).continuous.comp_continuousOn hc).congr
    fun p hp => (hd _ hp.1 _ hp.2).hasFDerivAt.fderiv

end MayerRatios.Continuation
