module

public import MayerRatios.UpperPressureTransform
public import MayerRatios.FiniteRay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace MayerRatios.Slit.Up

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ}

lemma differentiated_term (f : Space d → ℝ) (z : ℂ) (t : ℝ) (n : ℕ) :
    Finite.differentiated (fun k => (graphMayer f k:ℂ) * z^k) n * (t:ℂ)^n =
      z * ((moment f n:ℂ) * (-((t:ℂ)*z))^n) := by
  simp only [Finite.differentiated, moment, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast]
  rw [pow_succ]
  have he : (-1:ℂ)^n * (-((t:ℂ)*z))^n = (t:ℂ)^n * z^n := by
    rw [← mul_pow, neg_one_mul, neg_neg, mul_pow]
  linear_combination -z * ((n:ℂ)+1) * graphMayer f (n+1) * he

/-- Termwise differentiation along each radius identifies the segment integral with
the pressure expansion including its constant term. -/
lemma radial_eq {R : ℝ} (f : Space d → ℝ) {g : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ g (region R))
    (he : ∀ w : ℂ, ‖w‖ < R⁻¹ → HasSum (fun n => (moment f n:ℂ)*(-w)^n) (g w))
    {z p : ℂ} (hz : ‖z‖ < R⁻¹)
    (hp : HasSum (fun n => (graphMayer f n:ℂ) * z^n) p) :
    radial g z = p := by
  let c := fun n : ℕ => (graphMayer f n:ℂ)*z^n
  have hsum : Summable c := hp.summable
  have hw (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖(t:ℂ)*z‖ < R⁻¹ :=
    (scale_norm ht).trans_lt hz
  have hc : ContinuousOn (fun t : ℝ => z * g ((t:ℂ)*z)) (Set.Icc 0 1) :=
    continuousOn_const.mul (ha.continuousOn.comp (f := fun t : ℝ => (t:ℂ)*z)
      (by fun_prop) (fun t ht => Or.inr (hw t ht)))
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt (Finite.ray c) (z * g ((t:ℂ)*z)) t := by
    obtain ⟨a,ha',hs⟩ := Finite.ray_derivative hsum (x := t) ⟨ht.1.le,ht.2⟩
    have e : a = z * g ((t:ℂ)*z) := hs.unique
      (((he _ (hw t ⟨ht.1.le,ht.2.le⟩)).mul_left z).congr_fun (differentiated_term f z t))
    exact e ▸ ha'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (Finite.ray_continuous hsum) hd (hc.intervalIntegrable_of_Icc zero_le_one)
  have hc₀ : c 0 = 0 := by simp [c,graphMayer]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_const_mul, Finite.ray_one, Finite.ray_zero, hc₀, sub_zero] at h
  exact h.trans hp.tsum_eq

end
end MayerRatios.Slit.Up
