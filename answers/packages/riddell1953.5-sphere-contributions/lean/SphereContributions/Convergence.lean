module

public import SphereContributions.Cotrees
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Absolute convergence of the massive integral in three dimensions. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]

private theorem edge_majorant :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * (1 + s^(-(3/4:ℝ)))) (Set.Ioi 0) volume := by
  have hf := Real.GammaIntegral_convergent (show 0 < (1:ℝ) by norm_num)
  have hg := Real.GammaIntegral_convergent (show 0 < (1/4:ℝ) by norm_num)
  rw [show (1/4:ℝ)-1 = -(3/4:ℝ) by norm_num] at hg
  simpa [mul_add, Pi.add_def] using hf.add hg

/-- Convergence at every boundary face, for arbitrary subcubic multigraphs
without loops or triple edges. -/
theorem density_integrable {b : I → Finset X} (h : goodKernel b univ) :
    IntegrableOn (density b) (octant I) volume := by
  let f (s : ℝ) := Real.exp (-s) * (1 + s^(-(3/4:ℝ)))
  have hm : Measurable (density b) := by
    unfold density symanzik
    fun_prop
  have ho : MeasurableSet (octant I) :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioi)
  have hf : IntegrableOn (fun t : I → ℝ => ∏ i, f (t i)) (octant I) volume := by
    rw [IntegrableOn, volume_pi, octant, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (f := fun _ => f) (fun _ => edge_majorant)
  apply hf.mono' hm.aestronglyMeasurable
  exact Filter.Eventually.mono (ae_restrict_mem ho) (fun _ ht => density_bound h ht)

end

end SphereContributions
