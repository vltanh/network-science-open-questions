module

public import ExcessFraction.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcessFraction


/-- Integrating the pantograph equation gives the integral fraction. See `thm:quotient`. -/
theorem quotient (f : ℝ → ℝ) (q x a b : ℝ) (hf : ∀ z, HasDerivAt f (f (q*z)) z)
    (h₀ : f ((a+b)*x) ≠ 0) (h₁ : f ((q*a+b)*x) ≠ 0) :
    ratio f q x (a,b) =
      1 / (1-(q-1)*x * branch q (ratio f q x) (a,b)) := by
  let g (u : ℝ) := (a+b+(q-1)*u)*x
  have hg (u : ℝ) : HasDerivAt g ((q-1)*x) u := by
    simpa [g] using ((((hasDerivAt_id' u).const_mul (q-1)).const_add (a+b)).mul_const x)
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun u => (hf u).continuousAt)
  have cg : Continuous g := continuous_iff_continuousAt.mpr (fun u => (hg u).continuousAt)
  have hder (u : ℝ) (_ : u ∈ Set.uIcc 0 a) :
      HasDerivAt (fun y => f (g y)) ((q-1)*x * f (q*g u)) u := by
    rw [mul_comm]
    exact (hf (g u)).comp u (hg u)
  have hcont : Continuous (fun u => (q-1)*x * f (q*g u)) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 a)
  rw [intervalIntegral.integral_const_mul] at hi
  have ga : g a = (q*a+b)*x := by unfold g; ring
  have gz : g 0 = (a+b)*x := by unfold g; ring
  rw [ga, gz] at hi
  have step (u : ℝ) :
      ratio f q x (b+q*u,q*(a-u)) = f (q*g u) / f ((q*a+b)*x) := by
    simp only [ratio, g]
    congr 2 <;> ring
  simp only [branch, step, intervalIntegral.integral_div, ← mul_div_assoc, hi]
  change f ((q*a+b)*x) / f ((a+b)*x) = _
  rw [show 1 - (f ((q*a+b)*x) - f ((a+b)*x)) / f ((q*a+b)*x) =
    f ((a+b)*x) / f ((q*a+b)*x) by field_simp; ring]
  rw [div_eq_iff h₀, one_div, inv_div, div_mul_cancel₀ _ h₀]

/-- The derivative in the rescaled vertex variable is the root quotient. See `thm:point`. -/
theorem point (f : ℝ → ℝ) (q t z : ℝ) (hf : ∀ x, HasDerivAt f (f (q*x)) x)
    (ht : 0 < t) (h₀ : f ((-z/t) * Real.exp (-t/2)) ≠ 0) :
    HasDerivAt (fun y => -t * Real.log (f ((-y/t) * Real.exp (-t/2))))
      (Real.exp (-t/2) * ratio f q ((-z/t)*Real.exp (-t/2)) (1,0)) z := by
  have hg : HasDerivAt (fun y => (-y/t)*Real.exp (-t/2)) ((-1/t)*Real.exp (-t/2)) z :=
    (((hasDerivAt_id' z).neg.div_const t).mul_const _)
  have hd := (((hf _).comp z hg).log h₀).const_mul (-t)
  simp only [ratio, mul_one, add_zero, one_mul]
  simp only [Function.comp_apply] at hd
  convert hd using 1
  field_simp

end ExcessFraction
