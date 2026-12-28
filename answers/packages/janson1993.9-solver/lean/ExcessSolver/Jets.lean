module

public import ExcessSolver.Chain

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

namespace ExcessSolver


private lemma D_power (u : S) (n : ℕ) :
    u * D (u^n) = (n:S) * u^n * D u := by
  cases n with
  | zero => simp [D]
  | succ n =>
    rw [D_pow, Nat.add_sub_cancel, pow_succ]
    ring

private lemma next_power (Y U L c p : S) (m : ℕ)
    (hu : Y * D U = U * L) (h : Y^m * c = U * p) :
    Y^(m+2) * D c = U * (Y * (Y * D p) + (Y*L - m*(Y * D Y))*p) := by
  have hd := congrArg D h
  rw [D_mul, D_mul] at hd
  rw [pow_add]
  linear_combination Y^2 * hd - Y*c * D_power Y m - (m:S)*Y*D Y * h + Y*p * hu

private lemma shift (A : P) (f : S) (n s : ℕ) :
    sub f (H A) * D (X^s * f^n) =
      X^s * f^n * ((s:S)*sub f (H A) + (n:S)*D f*sub f (part 2 A)) := by
  have hd : D (X^s) = (s:S)*X^s := by
    cases s with
    | zero => simp [D]
    | succ s =>
      rw [D_pow, Nat.add_sub_cancel, pow_succ, show D X = X by simp [D]]
      ring
  have hv : sub f v = f := by simp [sub, v, MvPolynomial.eval₂Hom_X']
  rw [D_mul, hd, H, map_mul, hv]
  linear_combination X^s * sub f (part 2 A) * D_power f n

/-- Every iterated derivative has a polynomial numerator with uniform denominators. See `lem:jets`. -/
theorem jets (A G : P) (f : S) (he : sub f A = 0) (n s k : ℕ) :
    (sub f (H A))^(2*k) * D^[k] (X^s * f^n * sub f G) =
      X^s * f^n * sub f (jet A G n s k) := by
  induction k with
  | zero => simp [jet]
  | succ k ih =>
    have hw : sub f w = D f := by simp [sub, w, MvPolynomial.eval₂Hom_X']
    rw [iterate_succ_apply', Nat.mul_succ, jet]
    simp only [map_mul, map_sub, map_add, map_natCast, map_ofNat, elimination A _ f he, hw]
    have h := next_power _ _ _ _ _ _ (shift A f n s) ih
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

end ExcessSolver
