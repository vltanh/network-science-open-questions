module

public import HallTables.Sweep

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HallTables


open scoped BigOperators

open Polynomial

/-- Separating the threes leaves a coefficient of a line polynomial. See `lem:profile`. -/
theorem profile (a d b j : ℕ) :
    2^j * ((sheet a d).coeff j).coeff b =
      2^j * (d.choose j : ℤ) * term a (d-j) b := by
  unfold sheet term line
  rw [coeff_C_mul,coeff_X_add_C_pow,← mul_assoc]
  rw [mul_comm _ ((d.choose j : ℕ) : Polynomial ℤ),← map_natCast (C : ℤ →+* Polynomial ℤ),
    coeff_C_mul]
  ring

private lemma logStep (P : Polynomial ℤ) (n : ℕ) :
    P * derivative (P^n) = C (n:ℤ) * P^n * derivative P := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ,pow_succ,Nat.cast_succ]
    ring

/-- The logarithmic derivative gives a differential equation with quadratic leading factor. See `lem:differential`. -/
theorem differential (a h : ℕ) :
    (1 + 4 * Polynomial.X + 3 * Polynomial.X^2) * Polynomial.derivative (line a h) =
      (Polynomial.C ((a:ℤ)+3*h) + Polynomial.C (3*((a:ℤ)+h))*Polynomial.X) * line a h := by
  let A : Polynomial ℤ := 1 + X
  let B : Polynomial ℤ := 1 + 3 * X
  have da : derivative A = 1 := by simp [A]
  have db : derivative B = 3 := by simp [B]
  have ab : 1 + 4 * X + 3 * X^2 = A*B := by unfold A B; ring
  rw [ab]
  change A * B * derivative (A^a * B^h) = _ * (A^a * B^h)
  rw [derivative_mul]
  calc
    _ = B * B^h * (A * derivative (A^a)) + A * A^a * (B * derivative (B^h)) := by ring
    _ = _ := by
      rw [logStep,logStep,da,db]
      simp only [A,B,map_add,map_mul,map_ofNat]
      ring

private lemma splitDerivative (a h : ℕ) :
    let P := line a h
    derivative P + C 4 * (X * derivative P) + C 3 * (X * (X * derivative P)) =
      C ((a:ℤ)+3*h) * P + C (3*((a:ℤ)+h)) * (X*P) := by
  dsimp only
  rw [← mul_assoc (C (3*((a:ℤ)+h))),← add_mul,← differential]
  simp only [map_ofNat]
  ring

/-- Consecutive line coefficients satisfy an exact three-term recurrence. See `thm:coefficients`. -/
theorem coefficients (a h : ℕ) :
    term a h 0 = 1 ∧ term a h 1 = (a:ℤ) + 3*h ∧
    ∀ b : ℕ, (b+2:ℤ) * term a h (b+2) =
      ((a:ℤ) + 3*h - 4*(b+1)) * term a h (b+1) +
      3 * ((a:ℤ)+h-b) * term a h b := by
  have first : (line a h).coeff 0 = 1 := by simp [line,coeff_zero_eq_eval_zero]
  refine ⟨first,?_,?_⟩
  · have e := congrArg (fun P : Polynomial ℤ => P.coeff 0) (splitDerivative a h)
    simp only [coeff_add,coeff_C_mul,coeff_derivative,first] at e
    simpa [term,coeff_zero_eq_eval_zero,line] using e
  · intro b
    have e := congrArg (fun P : Polynomial ℤ => P.coeff (b+1)) (splitDerivative a h)
    simp only [coeff_add,coeff_C_mul,coeff_X_mul,coeff_derivative,Nat.cast_add,Nat.cast_one] at e
    have prev : ((X * derivative (line a h)).coeff b) = (b:ℤ) * term a h b := by
      cases b with
      | zero => simp [coeff_zero_eq_eval_zero]
      | succ b =>
        rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]
        exact mul_comm _ _
    rw [prev] at e
    unfold term at *
    linarith

end HallTables
