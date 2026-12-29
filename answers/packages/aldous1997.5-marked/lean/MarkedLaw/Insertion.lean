module

public import MarkedLaw.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkedLaw



/-- A removed length shifts the drift parameter. See `lem:shift`. -/
theorem shift (t x y : ℝ) : F t (x+y) = F t x + F (t-x) y := by
  unfold F
  ring

/-- The stopped likelihood of a single insertion factors. See `lem:insert`. -/
theorem insertion (t l s w u x a : ℝ) :
    Real.exp (logWeight t l (s+x) (w + (l-u)*x + a)) =
      Real.exp (a - u*x - F t x) * Real.exp (logWeight (t-x) l s w) := by
  rw [← Real.exp_add]
  unfold logWeight
  rw [add_comm s x, shift]
  congr 1
  ring

/-- The finite tuple contributes independent exponential factors. See `thm:many`. -/
theorem many (t l s w : ℝ) (n : ℕ) (u x a : ℕ → ℝ) :
    Real.exp (logWeight t l (s + ∑ i ∈ range n, x i)
      (w + ∑ i ∈ range n, ((l-u i)*x i + a i))) =
    Real.exp (-F t (∑ i ∈ range n, x i)) *
      (∏ i ∈ range n, Real.exp (a i - u i*x i)) *
      Real.exp (logWeight (t - ∑ i ∈ range n, x i) l s w) := by
  let X := ∑ i ∈ range n, x i
  let A := ∑ i ∈ range n, (a i - u i*x i)
  have he : (∑ i ∈ range n, ((l-u i)*x i + a i)) = (l-0)*X + A := by
    unfold X A
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he, ← add_assoc w, insertion t l s w 0 X A, ← Real.exp_sum]
  unfold X A
  simp_rw [zero_mul, sub_zero, ← Real.exp_add]
  congr 1
  ring

/-- The Poisson probability cancels the area tilt. See `lem:cancel`. -/
theorem cancel (a : ℝ) (k : ℕ) :
    Real.exp a * (Real.exp (-a) * a^k / (k.factorial : ℝ)) = a^k / (k.factorial : ℝ) := by
  rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add]
  simp

end MarkedLaw
