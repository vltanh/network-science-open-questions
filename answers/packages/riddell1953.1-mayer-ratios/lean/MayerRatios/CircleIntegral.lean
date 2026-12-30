module

public import MayerRatios.FiniteRay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace MayerRatios.Continuation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

private lemma term {d : ℕ} (f : Space d → ℝ) (z : ℂ) (s : ℝ) (n : ℕ) :
    Finite.differentiated (fun k => (mayer f k : ℂ) * z^k) n * (s:ℂ)^n =
      z * ((((growth f)⁻¹ ^ n * rooted f n : ℝ) : ℂ) * ((s:ℂ)*(-z/(radius f:ℂ)))^n) := by
  have hg : (growth f:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have h : (growth f:ℂ)⁻¹ * ((s:ℂ)*(-z/(radius f:ℂ))) = -(mass f:ℂ)*z*s := by
    rw [radius,Complex.ofReal_inv,div_inv_eq_mul,Complex.ofReal_mul]
    field_simp
  simp only [Finite.differentiated,mayer,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_inv]
  rw [← mul_assoc,mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero n),pow_succ,
    mul_comm ((growth f:ℂ)⁻¹^n) (rooted f n : ℂ),mul_assoc (rooted f n : ℂ),
    ← mul_pow,h,mul_pow,mul_pow]
  ring

/-- The integral along the segment from the origin recovers the pressure series. -/
theorem integrate {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {F : ℂ → ℂ}
    (hs : ∀ w : ℂ, ‖w‖ < 1 →
      HasSum (fun n => (((growth f)⁻¹ ^ n * rooted f n : ℝ) : ℂ) * w^n) (F w))
    (hc : ∀ w : ℂ, ‖w‖ < 1 → ContinuousAt F w)
    {z : ℂ} (hz : ‖z‖ < radius f) :
    HasSum (fun n => (mayer f n : ℂ) * z^n)
      (z * ∫ s in Set.Icc (0:ℝ) 1, F ((s:ℂ)*(-z/(radius f:ℂ)))) := by
  let c := fun n : ℕ => (mayer f n : ℂ) * z^n
  let w := fun s : ℝ => (s:ℂ)*(-z/(radius f:ℂ))
  have hr : 0 < radius f := (activityLaw hd hf).1
  have hsum : Summable c := (activityLaw hd hf).2.2.1 z hz
  have hw (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) : ‖w s‖ < 1 := by
    unfold w
    rw [norm_mul,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg h.1,
      Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_left (div_nonneg (norm_nonneg _) hr.le) h.2).trans_lt
      ((div_lt_one hr).mpr hz)
  have hcont : ContinuousOn (fun s => z * F (w s)) (Set.Icc 0 1) := by
    intro s h
    have hc' : ContinuousAt w s := by unfold w; fun_prop
    exact (continuousAt_const.mul ((hc _ (hw s h)).comp hc')).continuousWithinAt
  have hderiv (s : ℝ) (h : s ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt (Finite.ray c) (z * F (w s)) s := by
    obtain ⟨a,ha,ha'⟩ := Finite.ray_derivative hsum (x := s) ⟨h.1.le,h.2⟩
    have he : a = z * F (w s) :=
      ha'.unique (((hs _ (hw s ⟨h.1.le,h.2.le⟩)).mul_left z).congr_fun (term f z s))
    exact he ▸ ha
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (Finite.ray_continuous hsum) hderiv (hcont.intervalIntegrable_of_Icc zero_le_one)
  have hc₀ : c 0 = 0 := by simp [c,mayer]
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_const_mul,Finite.ray_one,Finite.ray_zero,hc₀,sub_zero] at h
  change HasSum c (z * ∫ s in Set.Icc (0:ℝ) 1, F (w s))
  rw [h]
  exact hsum.hasSum

end
end MayerRatios.Continuation
