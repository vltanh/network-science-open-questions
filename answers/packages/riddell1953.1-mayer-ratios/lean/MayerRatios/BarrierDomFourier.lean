module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

namespace MayerRatios.Barrier.Dominance

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped FourierTransform

def point (x y : ℝ) : ℂ := x + y*Complex.I

@[simp] lemma point_re (x y : ℝ) : (point x y).re = x := by simp [point]
@[simp] lemma point_im (x y : ℝ) : (point x y).im = y := by simp [point]

/-- Inversion at positive lengths requires continuity only away from the endpoint. -/
lemma invert {r : ℝ → ℂ} {F : ℂ → ℂ} {c : ℝ} (hcont : Continuous r)
    (hl : ∀ q : ℂ, q.re = c →
      let f := fun L : ℝ => Complex.exp (-q*L) * r L
      IntegrableOn f (Set.Ici 0) ∧ (∫ L in Set.Ici 0, f L) = F q)
    (hint : Integrable (fun y : ℝ => F (point c y))) {L : ℝ} (hL : 0 < L) :
    r L = |(2*Real.pi)⁻¹| •
      (∫ y : ℝ, Complex.exp (point c y*L) * F (point c y)) := by
  let g := fun x : ℝ => Complex.exp (-(c:ℂ)*x) * r x
  let f := (Set.Ici (0:ℝ)).indicator g
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ici).mpr (hl c rfl).1
  have he : f =ᶠ[𝓝 L] g := by
    filter_upwards [eventually_gt_nhds hL] with x hx
    exact Set.indicator_of_mem (Set.mem_Ici.mpr hx.le) _
  have hc : ContinuousAt f L := (continuousAt_congr he).mpr (by unfold g; fun_prop)
  have hhat : 𝓕 f = fun t : ℝ => F (point c (2*Real.pi*t)) := by
    funext t
    rw [Real.fourier_real_eq_integral_exp_smul,← (hl _ (point_re c (2*Real.pi*t))).2,
      ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ Set.Ici (0:ℝ)
    · unfold f g
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,smul_eq_mul,← mul_assoc,
        ← Complex.exp_add]
      congr 2
      unfold point
      push_cast
      ring
    unfold f
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,smul_zero]
  have h'f : Integrable (𝓕 f) := by
    rw [hhat]
    exact hint.comp_mul_left' Real.two_pi_pos.ne'
  have hi := hf.fourierInv_fourier_eq h'f hc
  rw [he.self_of_nhds,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hi
  have heq : r L = Complex.exp ((c:ℂ)*L) * g L := by
    unfold g
    rw [← mul_assoc,← Complex.exp_add]
    simp
  rw [heq,← hi,← integral_const_mul,
    ← Measure.integral_comp_mul_left (fun y : ℝ => Complex.exp (point c y*L) * F (point c y))
      (2*Real.pi)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hhat,smul_eq_mul,← mul_assoc,← Complex.exp_add]
  congr 2
  unfold point
  push_cast
  ring

end
end MayerRatios.Barrier.Dominance
