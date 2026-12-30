module

public import CycleVariance.Contract

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CycleVariance



/-- A statistic orthogonal to the observations witnesses unexplained variance. See `lem:res`. -/
theorem residual {I : Type} [Fintype I] (w Y C h : I → ℝ)
    (hc : ∀ f : ℝ → ℝ, ∑ i, w i * C i * f (h i) = 0)
    (hw : ∀ i, 0 ≤ w i) (g : ℝ → ℝ) :
    (∑ i, w i * C i * Y i)^2 ≤
      (∑ i, w i * C i^2) * (∑ i, w i * (Y i - g (h i))^2) := by
  have hh := sum_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt (w i) * C i)
    (fun i => Real.sqrt (w i) * (Y i-g (h i)))
  simp only [mul_pow,Real.sq_sqrt (hw _)] at hh
  convert hh using 2
  have hz := hc g
  rw [← sub_zero (∑ i, w i * C i * Y i),← hz,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [show Real.sqrt (w i) * C i * (Real.sqrt (w i) * (Y i-g (h i))) =
    (Real.sqrt (w i))^2*C i*(Y i-g (h i)) by ring,Real.sq_sqrt (hw i)]
  ring

/-- A bucket mean gives the squared error decomposition for every forecast. See `lem:pred`. -/
theorem predict {I : Type} [Fintype I] (w f Y h : I → ℝ)
    (hc : ∀ g : ℝ → ℝ, ∑ i, w i * (Y i - f i) * g (h i) = 0)
    (hf : ∃ g : ℝ → ℝ, ∀ i, f i = g (h i)) (g : ℝ → ℝ) :
    (∑ i, w i * (Y i - g (h i))^2) =
    (∑ i, w i * (Y i - f i)^2) + ∑ i, w i * (f i - g (h i))^2 := by
  obtain ⟨g₀,hg⟩ := hf
  have hz := hc (fun u => g₀ u-g u)
  have he : (∑ i, w i * (Y i - g (h i))^2) =
      (∑ i, w i * (Y i - f i)^2) + (∑ i, w i * (f i - g (h i))^2) +
      2 * ∑ i, w i * (Y i - f i) * (g₀ (h i)-g (h i)) := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hg]
    ring
  simpa only [hz,mul_zero,add_zero] using he

end CycleVariance
