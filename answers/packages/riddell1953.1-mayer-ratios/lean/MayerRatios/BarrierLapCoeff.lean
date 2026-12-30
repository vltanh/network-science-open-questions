module

public import MayerRatios.BarrierLapKernel
public import MayerRatios.GapSandwich

@[expose] public section

namespace MayerRatios.Barrier.Interval

open Filter MeasureTheory Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {s : ℂ}

lemma occupied (hf : Nearest f) (n : ℕ) (hs : 0 < s.re) :
    Integrable (scaled f s true n) volume ∧
      (∫ L, scaled f s true n L) = s⁻¹ * omegaGap f s ^ n := by
  induction n with
  | zero =>
    have h : scaled f s true 0 = tailExp s 0 := by
      funext L
      rw [scaled,empty,Complex.ofReal_one,mul_one]
    rw [h,tail_integral hs]
    exact ⟨tail_integrable hs _,by simp⟩
  | succ n ih =>
    have hi := occupied_gap hf.toRepulsive hs
    rw [convolve hf]
    refine ⟨hi.integrable_convolution _ ih.1,?_⟩
    rw [integral_convolution _ hi ih.1,ih.2]
    change omegaGap f s * (s⁻¹ * omegaGap f s ^ n) = _
    ring

lemma free (hf : Nearest f) (n : ℕ) (hs : 0 < s.re) :
    Integrable (scaled f s false (n+1)) volume ∧
      (∫ L, scaled f s false (n+1) L) = (s^2)⁻¹ * omegaGap f s ^ n := by
  obtain ⟨hi,he⟩ := occupied hf n hs
  rw [convolve hf,free_gap]
  refine ⟨(tail_integrable hs _).integrable_convolution _ hi,?_⟩
  rw [integral_convolution _ (tail_integrable hs _) hi,tail_integral hs,he]
  change Complex.exp (-s*(0:ℝ)) / s * (s⁻¹ * omegaGap f s ^ n) = _
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_div,← mul_assoc,← sq,inv_pow]

lemma free_identity (f : Space 1 → ℝ) (s : ℂ) (n : ℕ) :
    scaled f s false n = (Set.Ici (0:ℝ)).indicator (fun L : ℝ =>
      Complex.exp (-s*L) * gasCoeff f (sectionBox L) n) := by
  funext L
  rw [scaled,free_coeff,tailExp,Set.indicator_mul_left]

/-- Consecutive gaps and two free ends give the full coefficient transform. -/
lemma coefficient_laplace (hf : Nearest f) (n : ℕ) (hs : 0 < s.re) :
    let term := fun L : ℝ => Complex.exp (-s*L) * gasCoeff f (sectionBox L) (n+1)
    IntegrableOn term (Set.Ici 0) ∧
      (∫ L in Set.Ici 0, term L) = (s^2)⁻¹ * omegaGap f s ^ n := by
  have he := free hf n hs
  rw [free_identity,integrable_indicator_iff measurableSet_Ici,
    integral_indicator measurableSet_Ici] at he
  exact he

/-- The real gap transform used in the pressure criterion. -/
lemma real_transform (hf : Nearest f) {u : ℝ} (hu : 0 < u) :
    Jacobi.transform f u (∫ y in Set.Ici (0:ℝ), Real.exp (-u*y) * (1-f (fun _ => y))) := by
  intro n
  have he := (coefficient_laplace hf n (s := (u:ℂ)) hu).2
  apply Complex.ofReal_injective
  rw [omega_integral] at he
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,
    ← integral_complex_ofReal,Complex.ofReal_exp,Complex.ofReal_neg]
  simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one] using he

lemma omega_bound (hf : Repulsive f) (hs : 0 < s.re) : ‖omegaGap f s‖ ≤ s.re⁻¹ := by
  have ht := (tail_integrable hs 0).norm
  have he : (∫ y, ‖tailExp s 0 y‖) = s.re⁻¹ := by
    simp only [tailExp,norm_indicator_eq_indicator_norm,Complex.norm_exp,
      Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hs),neg_div_neg_eq,mul_zero,Real.exp_zero,one_div]
  rw [omegaGap,← he]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (occupied_gap hf hs).norm ht fun y => ?_)
  rw [gap,norm_mul,Complex.norm_real,gate,ite_eq_left rfl,
    Real.norm_of_nonneg (sub_nonneg.mpr (hf.le_one _))]
  exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (hf.nonneg _))

end
end MayerRatios.Barrier.Interval
