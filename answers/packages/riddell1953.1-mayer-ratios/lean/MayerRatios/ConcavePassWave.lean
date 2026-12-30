module

public import MayerRatios.ConcavePassSamples

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Mesh

variable {τ : Measure ℝ}

def kernel (x u t : ℝ) : ℂ := Complex.exp ((t:ℂ) * -((x:ℂ) + (u:ℂ)*Complex.I))

lemma point_kernel (x u : ℝ) (n i : ℕ) :
    kernel x u (point n i) = Complex.exp (-(u:ℂ)*Complex.I) *
      ((Real.exp (-x * point n i):ℂ) *
      Complex.exp (-((i:ℂ) * ((u/(n:ℝ):ℝ):ℂ)) * Complex.I)) := by
  rw [kernel, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold point
  push_cast
  ring

lemma integral_wave [IsFiniteMeasure τ] (x u : ℝ) (n : ℕ) :
    (∫ t, steps (kernel x u) n t ∂τ) =
      Complex.exp (-(u:ℂ)*Complex.I) * wave (n+1) (weight τ x n) (u/(n:ℝ)) := by
  rw [steps_integral, wave, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [point_kernel, weight, ite_eq_left (mem_range.mp hi), Complex.ofReal_mul]
  ring

lemma wave_limit (ht : Thresholds 1 τ) (x u : ℝ) :
    Tendsto (fun n => ‖wave (n+1) (weight τ x n) (u/(n:ℝ))‖) atTop
      (𝓝 ‖Threshold.F τ (-((x:ℂ) + (u:ℂ)*Complex.I))‖) := by
  have := ht.law
  have hg : Continuous (kernel x u) := by
    unfold kernel
    fun_prop
  apply (integral_limit ht hg).norm.congr
  intro n
  rw [integral_wave, norm_mul]
  simp [Complex.norm_exp, Complex.mul_re]

end Mesh

end
end MayerRatios.Concave
