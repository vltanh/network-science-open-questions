module

public import MayerRatios.SectorDefs
public import MayerRatios.ThresholdArcBase

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology MeasureTheory Threshold.Curve
open scoped Classical
noncomputable section

namespace Tie

variable {τ : Measure ℝ} {x t : ℝ}

def base (τ : Measure ℝ) (x : ℝ) := ∫ t, Real.exp (-x*t) ∂τ

def moment (τ : Measure ℝ) (x b : ℝ) := ∫ t, (t-b)^2 * Real.exp (-x*t) ∂τ

lemma base_pos (ht : Thresholds 1 τ) (x : ℝ) : 0 < base τ x :=
  positive_integral ht (by fun_prop) (.of_forall fun _ => Real.exp_pos _)

lemma base_atom (ht : Thresholds 1 τ) (x : ℝ) : τ.real {1} * Real.exp (-x) ≤ base τ x := by
  let := ht.law
  let f := fun t : ℝ => Real.exp (-x*t)
  have hi : Integrable f τ := finite_integral ht (by unfold f; fun_prop)
  have h : (∫ t in {1}, f t ∂τ) ≤ ∫ t, f t ∂τ :=
    setIntegral_le_integral hi (.of_forall fun _ => (Real.exp_pos _).le)
  simpa only [integral_singleton,f,mul_one,smul_eq_mul,base] using h

lemma square_exp (u : ℝ) (hu : 0 ≤ u) :
    u^2 * Real.exp (-u) ≤ 4 * Real.exp (-2) := by
  have he : u/2 ≤ Real.exp (u/2-1) := by linarith only [Real.add_one_le_exp (u/2-1)]
  have h := pow_le_pow_left₀ (by positivity) he 2
  have hs : u^2 ≤ 4 * Real.exp (u/2-1)^2 := by linarith only [h]
  refine (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,sq,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

lemma scaled (hx : 0 ≤ x) (ht : 1 ≤ t) :
    x^2 * ((t-1)^2 * Real.exp (-x*t)) ≤ 4 * Real.exp (-2) * Real.exp (-x) := by
  have h := square_exp (x*(t-1)) (mul_nonneg hx (sub_nonneg.mpr ht))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (Real.exp_pos (-x)).le)
  rw [mul_assoc,← Real.exp_add,show -(x*(t-1)) + -x = -x*t by ring,mul_pow,mul_assoc]

lemma moment_bound (ht : Thresholds 1 τ) (hx : 0 ≤ x) :
    (1+x^2) * moment τ x 1 ≤ base τ x + 4 * Real.exp (-2) * Real.exp (-x) := by
  let := ht.law
  have hi : Integrable (fun t : ℝ => (t-1)^2 * Real.exp (-x*t)) τ :=
    finite_integral ht (by fun_prop)
  have hu : moment τ x 1 ≤ base τ x := by
    refine integral_mono_ae hi (finite_integral ht (by fun_prop)) ?_
    filter_upwards [ht.bounds] with t h
    have h₀ : 0 ≤ t-1 := sub_nonneg.mpr h.1
    have h₁ : t-1 ≤ 1 := by linarith only [h.2]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ h₀ h₁)
  rw [add_mul,one_mul]
  refine add_le_add hu ?_
  rw [moment,← integral_const_mul]
  have h := integral_mono_ae (hi.const_mul (x^2))
    (integrable_const (4 * Real.exp (-2) * Real.exp (-x)))
    (ht.bounds.mono fun _ h => scaled hx h.1)
  simpa only [integral_const,probReal_univ,one_smul] using h

end Tie

open Tie

/-- An atom at the endpoint controls the scaled tilted variance. -/
theorem atomBound {τ : Measure ℝ} (ht : Thresholds 1 τ) (hm : 0 < τ {1}) :
    Concentrated τ := by
  let := ht.law
  have hp : 0 < τ.real {1} := ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  refine ⟨1 + 4 * Real.exp (-2) / τ.real {1},fun x hx => ⟨1,?_⟩⟩
  refine (moment_bound ht hx).trans ?_
  rw [add_mul,one_mul]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left (base_atom ht x)
    (by positivity)))
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']

end
end MayerRatios.Sector
