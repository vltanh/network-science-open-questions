module

public import MayerRatios.CompactMomentMeasure

@[expose] public section

namespace MayerRatios.Slit

open Filter Topology Finset Polynomial MeasureTheory Threshold.Spectral
open scoped Classical
noncomputable section

namespace Compact

variable {u : ℕ → ℝ} {R : ℝ}

/-- Inverse affine transformation of the Bernstein grid. -/
def rescale (R : ℝ) (x : Interval) := 2*R*x.val + (-R)

lemma rescale_continuous (R : ℝ) : Continuous (rescale R) := by
  unfold rescale
  fun_prop

lemma rescale_range (hr : 0 < R) (x : Interval) : |rescale R x| ≤ R := by
  unfold rescale
  rw [abs_le]
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg (by positivity) x.2.1)
  have h := mul_le_mul_of_nonneg_left x.2.2 (show 0 ≤ 2*R by positivity)
  linarith

lemma affine_power (hr : 0 < R) (n : ℕ) : (X:ℝ[X])^n =
    ∑ k ∈ range (n+1), ((2*R)^k * (-R)^(n-k) * n.choose k) • (coordinate R)^k := by
  conv_lhs => rw [← inverse_coordinate hr,add_pow]
  refine sum_congr rfl fun k _ => ?_
  simp only [← C_mul',map_mul,map_pow,map_natCast,mul_pow]
  ring

lemma rescale_moment (hr : 0 < R) (ν : FiniteMeasure Interval)
    (hν : ∀ r : ℕ, (∫ x : Interval, x.val^r ∂(ν : Measure Interval)) =
      functional u (coordinate R ^ r)) (n : ℕ) :
    (∫ x : Interval, (rescale R x)^n ∂(ν : Measure Interval)) = u n := by
  simp only [rescale,add_pow]
  rw [integral_finsetSum,← monomial_value u n,affine_power hr,map_sum]
  · refine sum_congr rfl fun k _ => ?_
    rw [map_smul,smul_eq_mul]
    simp only [mul_pow,integral_mul_const,integral_const_mul,hν]
    ring
  intro k _
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_compactSpace _)

end Compact

/-- A positive Hankel functional of at most exponential growth is a compact moment law. -/
theorem compactMoment {u : ℕ → ℝ} {C R : ℝ} (hc : 0 < C) (hr : 0 < R)
    (hb : ∀ n, |u n| ≤ C * R^n) (hp : ∀ k (a : Fin k → ℝ), 0 ≤ hankel u k a) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      (∀ᵐ x ∂μ, |x| ≤ R) ∧ ∀ n : ℕ, (∫ x, x^n ∂μ) = u n := by
  obtain ⟨ν,hν⟩ := Compact.unit_moment hc hr hb hp
  have hm := (Compact.rescale_continuous R).measurable
  refine ⟨(ν : Measure Compact.Interval).map (Compact.rescale R),by infer_instance,?_,?_⟩
  · rw [ae_map_iff hm.aemeasurable (by measurability)]
    exact Eventually.of_forall (Compact.rescale_range hr)
  intro n
  rw [integral_map hm.aemeasurable (by fun_prop)]
  exact Compact.rescale_moment hr ν hν n

end
end MayerRatios.Slit
