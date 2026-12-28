module

public import ExcessSolver.Existence

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

namespace ExcessSolver


lemma D_mul (f g : S) : D (f*g) = D f*g + f*D g := by
  simp only [D, Derivation.leibniz, smul_eq_mul]
  ring

lemma D_pow (f : S) (n : ℕ) : D (f^n) = (n:S) * f^(n-1) * D f := by
  simp only [D, derivative_pow]
  ring

private lemma D_add (a b : S) : D (a+b) = D a + D b := by simp [D, mul_add]

private lemma gen_chain (i : Fin 3) (f : S) :
    D (sub f (MvPolynomial.X i)) =
      X * sub f (part 0 (MvPolynomial.X i)) +
      D f * sub f (part 1 (MvPolynomial.X i)) +
      D (D f) * sub f (part 2 (MvPolynomial.X i)) := by
  fin_cases i <;> norm_num [part, MvPolynomial.pderiv_X, Pi.single_apply,
    sub, MvPolynomial.eval₂Hom_X', D]

/-- Euler differentiation commutes with polynomial substitution via the chain rule. See `lem:chain`. -/
theorem chain (p : P) (f : S) :
    D (sub f p) = X * sub f (part 0 p) + D f * sub f (part 1 p) +
      D (D f) * sub f (part 2 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sub, part, D]
  | add p q hp hq =>
    rw [map_add, D_add, hp, hq]
    simp only [part, map_add]
    ring
  | mul_X p i h =>
    rw [map_mul, D_mul, h, gen_chain]
    simp only [part, MvPolynomial.pderiv_mul, map_add, map_mul]
    ring

/-- Polynomial differentiation eliminates the second series derivative. See `lem:elimination`. -/
theorem elimination (A p : P) (f : S) (he : sub f A = 0) :
    sub f (T A p) = sub f (H A) * D (sub f p) := by
  have h := chain A f
  rw [he, show D 0 = 0 by simp [D]] at h
  have hz : sub f z = X := by simp [sub, z, MvPolynomial.eval₂Hom_X']
  have hv : sub f v = f := by simp [sub, v, MvPolynomial.eval₂Hom_X']
  have hw : sub f w = D f := by simp [sub, w, MvPolynomial.eval₂Hom_X']
  simp only [T, H, map_mul, map_sub, map_add, hz, hv, hw, chain]
  linear_combination f * sub f (part 2 p) * h

end ExcessSolver
