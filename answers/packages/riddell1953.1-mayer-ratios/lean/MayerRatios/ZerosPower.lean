module

public import MayerRatios.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

namespace MayerRatios.Zeros

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

private lemma linear_factor (w : ℂ) :
    ∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n : ℕ => z^n * (-(-1:ℂ)^n / n * w^n))
      (Complex.log (1+w*z)) := by
  have ht : Tendsto (fun z : ℂ => w*z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℂ) (x := 𝓝 0)).const_mul w
  filter_upwards [ht.eventually (hasFPowerSeriesAt_iff'.mp hasFPowerSeriesAt_clog_one_add)]
    with z hz
  refine hz.congr_fun fun n => ?_
  simp only [sub_zero,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,mul_pow]
  ring

private lemma log_product {g : ℂ → ℂ} {k : ℕ} (w : Fin k → ℂ) (hg : AnalyticAt ℂ g 0) :
    HasFPowerSeriesAt (fun z => g z + ∑ i, Complex.log (1+w i*z))
      (.ofScalars ℂ (fun n => iteratedDeriv n g 0 / n.factorial +
        -(-1:ℂ)^n / n * ∑ i, w i^n)) 0 := by
  apply hasFPowerSeriesAt_iff'.mpr
  have hf := eventually_all.mpr (fun i => linear_factor (w i))
  filter_upwards [hf,hasFPowerSeriesAt_iff'.mp hg.hasFPowerSeriesAt] with z hz hg'
  refine (hg'.add (hasSum_sum (s := univ) (fun i _ => hz i))).congr_fun fun n => ?_
  simp only [sub_zero,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,mul_sum,mul_add]

private lemma log_local {f : ℂ → ℂ} (hf : ContinuousAt f 0) (h₀ : f 0 = 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), Complex.log (Complex.exp (f z)) = f z := by
  have h := (Complex.continuous_im.tendsto (f 0)).comp hf
  rw [h₀,Complex.zero_im] at h
  filter_upwards [h.eventually (eventually_gt_nhds (neg_lt_zero.mpr Real.pi_pos)),
    h.eventually (eventually_lt_nhds Real.pi_pos)] with z hl hr
  exact Complex.log_exp hl hr.le

/-- Comparing the logarithmic Taylor coefficients of a product with the sum over its zeros. -/
theorem power_sums {Z g : ℂ → ℂ} {b : ℕ → ℝ} {k : ℕ} (w : Fin k → ℂ)
    (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 0) (hb : b 0 = 0)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), (Z z = Complex.exp (g z) * ∏ i, (1 + w i * z)) ∧
      Summable (fun n => (b n : ℂ) * z^n) ∧ Z z = Complex.exp (∑' n, (b n : ℂ) * z^n))
    (n : ℕ) :
    (∑ i, w i ^ (n+2)) - ((-1:ℂ)^(n+1) * (n+2:ℂ) * b (n+2)) =
      (-1:ℂ)^n * iteratedDeriv (n+2) g 0 / ((n+1).factorial:ℂ) := by
  let B := fun z : ℂ => ∑' n, (b n : ℂ) * z^n
  have hB : HasFPowerSeriesAt B (.ofScalars ℂ (fun n => (b n : ℂ))) 0 := by
    apply hasFPowerSeriesAt_iff'.mpr
    filter_upwards [h] with z hz
    refine hz.2.1.hasSum.congr_fun fun n => ?_
    simp [mul_comm]
  have hB₀ : B 0 = 0 := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq,hb] using
      (hB.coeff_zero (fun _ => (0:ℂ))).symm
  have hF := log_product w hg
  have he : ∀ᶠ z in 𝓝 (0:ℂ), B z = g z + ∑ i, Complex.log (1+w i*z) := by
    have hn : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i, 1+w i*z ≠ 0 := by
      apply eventually_all.mpr
      intro i
      have ht : ContinuousAt (fun z => 1+w i*z) 0 := by fun_prop
      exact ht.eventually (eventually_ne_nhds (by simp))
    filter_upwards [h,hn,log_local hB.continuousAt hB₀,
      log_local hF.continuousAt (by simp [h₀])] with z hz hne h₁ h₂
    have hex : Complex.exp (B z) = Complex.exp (g z + ∑ i, Complex.log (1+w i*z)) := by
      rw [Complex.exp_add,Complex.exp_sum]
      simp_rw [Complex.exp_log (hne _)]
      exact hz.2.2.symm.trans hz.1
    exact h₁.symm.trans ((congrArg Complex.log hex).trans h₂)
  have hc := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (hB.eq_formalMultilinearSeries_of_eventually hF he)) (n+2)
  have hfact : ((n+2).factorial:ℂ) = (n+2:ℂ)*((n+1).factorial : ℂ) := by
    rw [Nat.factorial_succ (n+1)]
    push_cast
    ring
  have hm : (n+2:ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  simp only [hfact,Nat.cast_add,Nat.cast_ofNat,pow_add (-1:ℂ) n 2,
    show (-1:ℂ)^2 = 1 by norm_num,mul_one] at hc
  have hs : (-1:ℂ)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  have ht : (n+2:ℂ) * b (n+2) = iteratedDeriv (n+2) g 0 / ((n+1).factorial:ℂ) -
      (-1:ℂ)^n * ∑ i, w i^(n+2) := by
    rw [hc]
    field_simp
    ring
  rw [pow_succ]
  linear_combination (-1:ℂ)^n * ht - (∑ i, w i^(n+2)) * hs

end
end MayerRatios.Zeros
