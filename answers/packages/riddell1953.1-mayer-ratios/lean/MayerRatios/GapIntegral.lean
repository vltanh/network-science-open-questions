module

public import MayerRatios.GapIntegralKernel

@[expose] public section

namespace MayerRatios.Jacobi

open MeasureTheory
open scoped Classical
noncomputable section

namespace Gap

variable {b s : ℝ}

lemma occupied (hb : b ∈ Set.Icc (4:ℝ) 6) (hf : Repulsive (shell b)) (n : ℕ) (hs : 0 < s) :
    Integrable (scaled b s true n) volume ∧
      (∫ L, scaled b s true n L) = s⁻¹ * omegaGap b s ^ n := by
  induction n with
  | zero =>
    have h : scaled b s true 0 = tailExp s 0 := by
      funext L
      rw [scaled,empty hf,mul_one]
    rw [h,tail_integral hs]
    exact ⟨tail_integrable hs _,by simp⟩
  | succ n ih =>
    obtain ⟨hi,hg⟩ := occupied_transform hb hs
    rw [convolve hf]
    refine ⟨hi.integrable_convolution _ ih.1,?_⟩
    rw [integral_convolution _ hi ih.1,hg,ih.2]
    change omegaGap b s * (s⁻¹ * omegaGap b s ^ n) = _
    ring

lemma free (hb : b ∈ Set.Icc (4:ℝ) 6) (hf : Repulsive (shell b)) (n : ℕ) (hs : 0 < s) :
    Integrable (scaled b s false (n+1)) volume ∧
      (∫ L, scaled b s false (n+1) L) = (s^2)⁻¹ * omegaGap b s ^ n := by
  obtain ⟨hi,he⟩ := occupied hb hf n hs
  rw [convolve hf,free_gap]
  refine ⟨(tail_integrable hs _).integrable_convolution _ hi,?_⟩
  rw [integral_convolution _ (tail_integrable hs _) hi,tail_integral hs,he]
  change Real.exp (-0*s) / s * (s⁻¹ * omegaGap b s ^ n) = _
  rw [neg_zero,zero_mul,Real.exp_zero,one_div,← mul_assoc,← sq,inv_pow]

lemma free_identity (hf : Repulsive (shell b)) (s : ℝ) (n : ℕ) :
    scaled b s false n = (Set.Ici (0:ℝ)).indicator (fun L : ℝ =>
      Real.exp (-s*L) * gasCoeff (shell b) (sectionBox L) n) := by
  funext L
  rw [scaled,free_coeff hf,tailExp,Set.indicator_mul_left]

lemma free_integrable (hb : b ∈ Set.Icc (4:ℝ) 6) (hf : Repulsive (shell b)) (n : ℕ)
    (hs : 0 < s) :
    IntegrableOn (fun L : ℝ => Real.exp (-s*L) * gasCoeff (shell b) (sectionBox L) (n+1))
      (Set.Ici 0) volume := by
  rw [← integrable_indicator_iff measurableSet_Ici,← free_identity hf]
  exact (free hb hf n hs).1

end Gap

/-- Transform of the labelled integral, including the two free ends. -/
theorem gap_transform (b : ℝ) (hb : b ∈ Set.Icc (4:ℝ) 6) (hf : Repulsive (shell b))
    (n : ℕ) (s : ℝ) (hs : 0 < s) :
    (∫ L : ℝ in Set.Ici 0, Real.exp (-s*L) *
      gasCoeff (shell b) (Set.Icc 0 (fun _ => L)) (n+1)) =
      (s^2)⁻¹ * ((Real.exp (-3*s) + Real.exp (-6*s) - Real.exp (-b*s)) / s)^n := by
  have h := (Gap.free hb hf n hs).2
  rw [Gap.free_identity hf,integral_indicator measurableSet_Ici] at h
  exact h

end
end MayerRatios.Jacobi
