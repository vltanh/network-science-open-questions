module

public import MayerRatios.UpperPressureIntegral

@[expose] public section

namespace MayerRatios.Slit.Up

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} {z : ℂ}

lemma kernel_bound {t : ℝ} (ht : |t| ≤ R) : ‖z*(t:ℂ)‖ ≤ ‖z‖*R := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

lemma no_pole (hr : 0 < R) (hz : z ∈ region R) {t : ℝ} (ht : |t| ≤ R) :
    1 + z*(t:ℂ) ≠ 0 := by
  rcases hz with h | h
  · by_cases ht' : t = 0
    · simp [ht']
    have him : (1 + z*(t:ℂ)).im ≠ 0 := by
      simpa [Complex.mul_im] using mul_ne_zero h.ne' ht'
    exact fun he => him (he ▸ Complex.zero_im)
  · have hl : ‖z*(t:ℂ)‖ < 1 := by
      rw [← one_div] at h
      exact (kernel_bound ht).trans_lt ((lt_div_iff₀ hr).mp h)
    intro he
    have he' : z * (t:ℂ) = -1 := eq_neg_of_add_eq_zero_right he
    simp [he'] at hl

def resolvent (μ : Measure ℝ) (z : ℂ) := ∫ t, (1 + z*(t:ℂ))⁻¹ ∂μ

lemma analytic_resolvent (hr : 0 < R) (hs : ∀ᵐ t ∂μ, |t| ≤ R) :
    AnalyticOnNhd ℂ (resolvent μ) (region R) := by
  let K := Set.Icc (-R) R
  have hm : ∀ᵐ t ∂μ, t ∈ K := hs.mono fun _ h => abs_le.mp h
  have hne (p : ℂ × ℝ) (hp : p ∈ region R ×ˢ K) :
      1 + p.1*(p.2:ℂ) ≠ 0 := no_pole hr hp.1 (abs_le.mpr hp.2)
  have hc : ContinuousOn (fun p : ℂ × ℝ => 1 + p.1*(p.2:ℂ)) (region R ×ˢ K) := by
    fun_prop
  refine analytic_integral (K := K) isCompact_Icc hm (open_region R)
    (g := fun w t => (1 + w*(t:ℂ))⁻¹)
    (g' := fun w t => -(t:ℂ) / (1 + w*(t:ℂ))^2)
    (hc.inv₀ hne) (ContinuousOn.div (by fun_prop) (hc.pow _) (fun p h => pow_ne_zero _ (hne p h)))
    ?_
  intro w hw t ht
  have h := ((hasDerivAt_id' w).mul_const (t:ℂ)).const_add 1
  simpa only [one_mul] using! h.inv (no_pole hr hw (abs_le.mpr ht))

lemma resolvent_sum (hr : 0 < R) (hs : ∀ᵐ t ∂μ, |t| ≤ R) (hz : ‖z‖ < R⁻¹) :
    HasSum (fun n : ℕ => ((∫ t, t^n ∂μ : ℝ) : ℂ)*(-z)^n) (resolvent μ z) := by
  have h : ‖z‖*R < 1 := (lt_div_iff₀ hr).mp (by simpa using hz)
  let b := fun (n : ℕ) (_ : ℝ) => (‖z‖*R)^n
  have hg := summable_geometric_of_lt_one (mul_nonneg (norm_nonneg z) hr.le) h
  have he : HasSum (fun n : ℕ => ∫ t, (-z*(t:ℂ))^n ∂μ) (resolvent μ z) := by
    refine hasSum_integral_of_dominated_convergence
      (μ := μ) (f := fun t => (1+z*(t:ℂ))⁻¹)
      (F := fun n t => (-z*(t:ℂ))^n) b (fun n => ?_) (fun n => ?_)
      (Eventually.of_forall fun _ => hg) (integrable_const (∑' n : ℕ, (‖z‖*R)^n)) ?_
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [hs] with t ht
      rw [norm_pow, neg_mul, norm_neg]
      exact pow_le_pow_left₀ (norm_nonneg _) (kernel_bound ht) _
    · filter_upwards [hs] with t ht
      have h' : ‖-z*(t:ℂ)‖ < 1 := by
        rw [neg_mul, norm_neg]
        exact (kernel_bound ht).trans_lt h
      simpa only [neg_mul, sub_neg_eq_add] using hasSum_geometric_of_norm_lt_one h'
  refine he.congr_fun fun n => ?_
  simp only [mul_pow, integral_const_mul, ← Complex.ofReal_pow, integral_complex_ofReal]
  rw [mul_comm]

/-- The derivative of the continued pressure, including the moments before the shift. -/
def series (u : ℕ → ℝ) (j : ℕ) (μ : Measure ℝ) (z : ℂ) :=
  resolvent μ z * (-z)^j + ∑ n ∈ range j, (u n:ℂ)*(-z)^n

lemma analytic_series (hr : 0 < R) (hs : ∀ᵐ t ∂μ, |t| ≤ R) (u : ℕ → ℝ) (j : ℕ) :
    AnalyticOnNhd ℂ (series u j μ) (region R) := by
  intro z hz
  have ha : AnalyticAt ℂ (fun w : ℂ => ∑ n ∈ range j, (u n:ℂ)*(-w)^n) z := by
    refine Finset.analyticAt_fun_sum _ fun n _ => ?_
    exact analyticAt_const.mul (analyticAt_id.neg.pow n)
  exact ((analytic_resolvent hr hs z hz).mul (analyticAt_id.neg.pow j)).add ha

lemma series_sum (hr : 0 < R) (hs : ∀ᵐ t ∂μ, |t| ≤ R)
    {u : ℕ → ℝ} {j : ℕ} (he : ∀ n : ℕ, (∫ t, t^n ∂μ) = u (n+j)) (hz : ‖z‖ < R⁻¹) :
    HasSum (fun n => (u n:ℂ)*(-z)^n) (series u j μ z) := by
  refine (hasSum_nat_add_iff j).mp ?_
  refine ((resolvent_sum hr hs hz).mul_right ((-z)^j)).congr_fun fun n => ?_
  rw [he, pow_add, mul_assoc]

end
end MayerRatios.Slit.Up
