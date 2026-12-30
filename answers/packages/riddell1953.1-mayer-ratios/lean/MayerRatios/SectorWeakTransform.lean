module

public import MayerRatios.SectorWeakAtoms

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Peaks

variable {h : ℝ}

def integrand (s : ℂ) (t : Interval) := Complex.exp ((t.val:ℂ) * -s)

lemma continuous_integrand (s : ℂ) : Continuous (integrand s) := by
  unfold integrand
  fun_prop

lemma kernel_law (σ : Laws) (s : ℂ) :
    kernel (law σ) s = ∫ t, integrand s t ∂(σ : Measure Interval) := by
  unfold kernel law Threshold.F
  exact integral_map measurable_subtypeVal.aemeasurable
    (show Continuous (fun x : ℝ => Complex.exp ((x:ℂ) * -s)) by fun_prop).aestronglyMeasurable

/-- Unnormalized mass of either added atom at the reference tilt. -/
def scale (h X : ℝ) := Real.exp (-(1+3*h/2)*X)

lemma scale_pos (h X : ℝ) : 0 < scale h X := Real.exp_pos _

def error (σ : Laws) (h X : ℝ) (w : ℂ) :=
  kernel (law σ) ((X:ℂ)+w) / (scale h X:ℂ)

lemma kernel_bound (σ : Laws) (hs : ∀ᵐ t ∂(σ : Measure Interval), 1+2*h ≤ t.val)
    {X : ℝ} (hx : 0 ≤ X) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖kernel (law σ) ((X:ℂ)+w)‖ ≤ tiny h X * scale h X := by
  rw [kernel_law]
  have hb : ∀ᵐ t ∂(σ : Measure Interval), ‖integrand ((X:ℂ)+w) t‖ ≤ tiny h X * scale h X := by
    filter_upwards [hs] with t ht
    rw [integrand,Complex.norm_exp,tiny,scale,← Real.exp_add,Real.exp_le_exp]
    simp only [Complex.mul_re,Complex.ofReal_im,Complex.neg_re,Complex.add_re,
      Complex.ofReal_re,zero_mul,sub_zero]
    have ht' : 0 ≤ t.val := zero_le_one.trans t.property.1
    linarith only [mul_nonneg ht' hw,mul_le_mul_of_nonneg_right ht hx]
  simpa using norm_integral_le_of_norm_le_const hb

lemma error_bound (σ : Laws) (hs : ∀ᵐ t ∂(σ : Measure Interval), 1+2*h ≤ t.val)
    {X : ℝ} (hx : 0 ≤ X) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖error σ h X w‖ ≤ tiny h X := by
  rw [error,norm_div,Complex.norm_of_nonneg (scale_pos _ _).le,
    div_le_iff₀ (scale_pos _ _)]
  exact kernel_bound σ hs hx hw

lemma atoms_balance {b : Interval} (hb : b.val = 1+h) (X : ℝ) (w : ℂ) :
    (tiny h X:ℂ) * integrand ((X:ℂ)+w) b + (tiny (3*h) X:ℂ) * integrand ((X:ℂ)+w) left =
      (scale h X:ℂ) * Barrier.Over.D h w := by
  simp only [integrand,hb,left,Barrier.Over.D,tiny,scale]
  push_cast
  rw [mul_add,add_comm (Complex.exp _ * _)]
  congr 1 <;> rw [← Complex.exp_add,← Complex.exp_add] <;> congr 1 <;> ring

lemma pair_transform (σ : Laws) {b : Interval} (hb : b.val = 1+h) (X : ℝ) (w : ℂ) :
    kernel (law (pair σ b h X)) ((X:ℂ)+w) =
      ((total h X:ℂ)⁻¹ * (scale h X:ℂ)) * (error σ h X w + Barrier.Over.D h w) := by
  rw [kernel_law,pair_integral _ _ _ _ (continuous_integrand _),Complex.real_smul,
    Complex.real_smul,Complex.real_smul,add_assoc,atoms_balance hb,
    ← kernel_law,Complex.ofReal_inv,mul_assoc,mul_add (scale h X:ℂ)]
  rw [error,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (scale_pos _ _).ne')]

lemma pair_tilt (σ : Laws) {b : Interval} (hb : b.val = 1+h) (X : ℝ) (w : ℂ) :
    tilt (law (pair σ b h X)) X w =
      (error σ h X w + Barrier.Over.D h w) / (error σ h X 0 + 2) := by
  have he := pair_transform σ hb X 0
  have h0 : Barrier.Over.D h 0 = 2 := by simp [Barrier.Over.D]; norm_num
  rw [add_zero,h0] at he
  rw [tilt,pair_transform σ hb,he,mul_div_mul_left _ _ (mul_ne_zero
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (total_pos _ _).ne'))
    (Complex.ofReal_ne_zero.mpr (scale_pos _ _).ne'))]

end Peaks

end
end MayerRatios.Sector
