module

public import MayerRatios.ThresholdResiduePole
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

namespace MayerRatios.Threshold.Residue

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {a z P M x : ℝ} {G : ℂ → ℂ} {s : ℂ}

def vertical (G : ℂ → ℂ) (z P : ℝ) (s : ℂ) :=
  Complex.I * (∫ y : ℝ in 0..s.im, regular G z P (s.re + y*Complex.I))

/-- The imaginary part of a primitive with real normalization. -/
def phase (G : ℂ → ℂ) (z P : ℝ) (s : ℂ) :=
  (vertical G z P s).im + (coefficient G z P).re * (s+P).arg

private lemma horiz_real (hg : Transform a G) (hp : Pole G z P M) (x t : ℝ) :
    (∫ y in x..t, regular G z P y).im = 0 := by
  have hne : ∀ᵐ y : ℝ, y ≠ -P := by
    rw [ae_iff]
    simp
  have he : (∫ y in x..t, regular G z P y) = ∫ y in x..t, ((regular G z P y).re:ℂ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hne] with y hy
    intro _
    exact Complex.ext rfl (regular_real hg hp y hy)
  rw [he,intervalIntegral.integral_ofReal,Complex.ofReal_im]

private def localPrimitive (G : ℂ → ℂ) (z P x : ℝ) (s : ℂ) :=
  Complex.wedgeIntegral x s (regular G z P) +
    coefficient G z P * Complex.log (s+P)

private lemma local_im (hg : Transform a G) (hp : Pole G z P M) (x : ℝ) (s : ℂ) :
    (localPrimitive G z P x s).im = phase G z P s := by
  simp only [localPrimitive,phase,vertical,Complex.wedgeIntegral,Complex.ofReal_re,
    Complex.ofReal_im,Complex.ofReal_zero,zero_mul,add_zero,smul_eq_mul,
    Complex.add_im,horiz_real hg hp,zero_add]
  rw [Complex.mul_im (coefficient G z P),Complex.log_im,coefficient_real hg,
    zero_mul,add_zero]

/-- Disks centered on the real axis give the same imaginary part on their overlaps. -/
lemma local_chart (hg : Transform a G) (hp : Pole G z P M)
    (hs : s.re + |s.im| < M) (hl : s + P ∈ Complex.slitPlane) :
    ∃ J : ℂ → ℂ, (∀ t, (J t).im = phase G z P t) ∧
      HasDerivAt J (G s / denominator G z s) s := by
  have he : s ≠ -(P:ℂ) := by
    intro h
    simp [h,Complex.mem_slitPlane_iff] at hl
  have hB : s ∈ Metric.ball (s.re:ℂ) (M-s.re) := by
    rw [Metric.mem_ball,dist_eq_norm,show s - (s.re:ℂ) = s.im * Complex.I by
      rw [sub_eq_iff_eq_add',Complex.re_add_im],norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    linarith
  have hd : DifferentiableOn ℂ (regular G z P) (Metric.ball (s.re:ℂ) (M-s.re)) := by
    intro t ht
    rw [Metric.mem_ball,dist_eq_norm] at ht
    apply (regular_analytic hg hp _).differentiableAt.differentiableWithinAt
    have h := (Complex.re_le_norm (t - (s.re:ℂ))).trans_lt ht
    rw [Complex.sub_re,Complex.ofReal_re] at h
    linarith
  have hw := hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn hB
  have hlog := ((hasDerivAt_id' s).add_const (P:ℂ)).clog hl
  have h := hw.fun_add (hlog.const_mul (coefficient G z P))
  rw [regular_eq hg hp he,show coefficient G z P * (1 / (s + P)) =
    coefficient G z P / (s + P) by ring,sub_add_cancel] at h
  exact ⟨_,local_im hg hp _,h⟩

lemma phase_cont (hg : Transform a G) (hp : Pole G z P M)
    (hs : s.re + |s.im| < M) (hl : s + P ∈ Complex.slitPlane) :
    ContinuousAt (phase G z P) s := by
  obtain ⟨J,hJ,hd⟩ := local_chart hg hp hs hl
  rw [show phase G z P = Complex.im ∘ J from funext fun t => (hJ t).symm]
  exact Complex.continuous_im.continuousAt.comp hd.continuousAt

lemma phase_deriv (hg : Transform a G) (hp : Pole G z P M)
    {σ : ℝ → ℂ} {v : ℂ} {y : ℝ} (hσ : HasDerivAt σ v y)
    (hs : (σ y).re + |(σ y).im| < M) (hl : σ y + P ∈ Complex.slitPlane) :
    HasDerivAt (fun t => phase G z P (σ t)) (G (σ y) / denominator G z (σ y) * v).im y := by
  obtain ⟨J,hJ,hd⟩ := local_chart hg hp hs hl
  simp_rw [← hJ]
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hd.comp y hσ)

end
end MayerRatios.Threshold.Residue
