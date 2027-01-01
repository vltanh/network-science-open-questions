module

public import ReceiverTest.NormalWeak
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

private lemma gaussian_moments :
    (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 ∧
    (∫ x : ℝ, x^4 ∂gaussianReal 0 1) = 3 := by
  let f := fun t : ℝ => Real.exp (t^2/2)
  have hd (t) : HasDerivAt f (t*f t) t := by
    convert (((hasDerivAt_id' t).pow 2).div_const 2).exp using 1
    dsimp [f]
    ring
  have h₁ : deriv f = fun t => t * f t := funext fun t => (hd t).deriv
  have h₂ : deriv (fun t => t*f t) = fun t => (1+t^2)*f t := by
    funext t
    rw [((hasDerivAt_id' t).fun_mul (hd t)).deriv]
    ring
  have h₃ : deriv (fun t => (1+t^2)*f t) = fun t => (3*t+t^3)*f t := by
    funext t
    have h : HasDerivAt (fun z => 1+z^2) (2*t) t := by
      simpa using (((hasDerivAt_id' t).pow 2).const_add 1)
    rw [(h.fun_mul (hd t)).deriv]
    ring
  have h₄ : deriv (fun t => (3*t+t^3)*f t) 0 = 3 := by
    have h : HasDerivAt (fun z => 3*z+z^3) 3 (0:ℝ) := by
      simpa using (((hasDerivAt_id' (0:ℝ)).const_mul 3).fun_add ((hasDerivAt_id' (0:ℝ)).pow 3))
    rw [(h.fun_mul (hd 0)).deriv]
    simp [f]
  have hm : mgf id (gaussianReal 0 1) = f := by
    rw [mgf_id_gaussianReal]
    simp [f]
  have ht (n : ℕ) : (∫ x : ℝ, x^n ∂gaussianReal 0 1) = iteratedDeriv n f 0 := by
    rw [← hm,iteratedDeriv_mgf_zero (by simp [integrableExpSet_id_gaussianReal])]
    rfl
  rw [ht 2,ht 4]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,h₁,h₂,h₃,h₄]
  simp [f]

def standardizedSquare (x : ℝ) := (x^2-1)/Real.sqrt 2

lemma square_moments :
    (∫ x, standardizedSquare x ∂gaussianReal 0 1) = 0 ∧
    (∫ x, (standardizedSquare ^ 2) x ∂gaussianReal 0 1) = 1 := by
  obtain ⟨h₂,h₄⟩ := gaussian_moments
  have hi₂ : Integrable (fun x => x^2) (gaussianReal 0 1) := by
    have h : MemLp id (↑(2:ℕ)) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
    simpa only [id_eq,Real.norm_eq_abs,sq_abs] using h.integrable_norm_pow (by norm_num)
  have hi₄ : Integrable (fun x => x^4) (gaussianReal 0 1) := by
    have h : MemLp id (↑(4:ℕ)) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
    have he (x : ℝ) : |x|^4 = x^4 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs,pow_mul]
    simpa only [id_eq,Real.norm_eq_abs,he] using h.integrable_norm_pow (by norm_num)
  constructor
  · unfold standardizedSquare
    rw [integral_div,integral_sub hi₂ (integrable_const _),h₂]
    simp
  · have he : standardizedSquare ^ 2 = fun x => (x^4 - 2*x^2 + 1)/2 := by
      funext x
      rw [Pi.pow_apply,standardizedSquare,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      ring
    have hi : Integrable (fun x => x^4 - 2*x^2) (gaussianReal 0 1) := hi₄.sub (hi₂.const_mul 2)
    rw [he,integral_div,integral_add hi (integrable_const _),
      integral_sub hi₄ (hi₂.const_mul _), integral_const_mul,h₄,h₂,integral_const]
    norm_num

end ReceiverTest
