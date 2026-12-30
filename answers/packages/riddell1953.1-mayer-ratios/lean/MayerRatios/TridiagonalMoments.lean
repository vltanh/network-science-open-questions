module

public import MayerRatios.TridiagonalProjection
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Degree.Support

@[expose] public section

namespace MayerRatios.Threshold.Spectral

open Finset Polynomial
open scoped Classical
noncomputable section

variable {M : ℕ → ℝ} {B : ℝ}

/-- Evaluate a polynomial by sending each power of X to its moment. -/
def functional (M : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := (basisMonomials ℝ).constr ℝ M

lemma monomial_value (M : ℕ → ℝ) (n : ℕ) : functional M (X^n) = M n := by
  rw [X_pow_eq_monomial]
  exact (basisMonomials ℝ).constr_basis ℝ M n

def polynomial {k : ℕ} (c : Fin k → ℝ) : ℝ[X] := ∑ i, c i • X^i.val

lemma represent (p : ℝ[X]) : ∃ k, ∃ c : Fin k → ℝ, p = polynomial c := by
  refine ⟨p.natDegree+1,fun i => p.coeff i.val,?_⟩
  calc
    _ = ∑ i ∈ range (p.natDegree+1), p.coeff i • X^i := by
      simpa only [C_mul'] using p.as_sum_range_C_mul_X_pow
    _ = _ := (Fin.sum_univ_eq_sum_range (fun i => p.coeff i • X^i) _).symm

/-- Shifted Hankel forms are the values of polynomial squares times powers of X. -/
lemma square (M : ℕ → ℝ) {k : ℕ} (c : Fin k → ℝ) (r : ℕ) :
    functional M (polynomial c * polynomial c * X^r) = hankel (fun n => M (n+r)) k c := by
  simp only [polynomial,hankel,sum_mul,mul_sum,map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [smul_mul_assoc,mul_smul_comm,← pow_add,map_smul,smul_eq_mul,monomial_value,mul_assoc]
  rw [Nat.add_comm j.val i.val]

lemma square_pos (hp : ∀ k (c : Fin k → ℝ), c ≠ 0 → 0 < hankel M k c)
    {p : ℝ[X]} (h : p ≠ 0) : 0 < functional M (p*p) := by
  obtain ⟨k,c,rfl⟩ := represent p
  have hn : c ≠ 0 := fun he => h (by simp [he,polynomial])
  have he := square M c 0
  simp only [pow_zero,mul_one,Nat.add_zero] at he
  exact (hp k c hn).trans_eq he.symm

lemma shift_bound (hb : ∀ k (c : Fin k → ℝ),
    hankel (fun n => M (n+2)) k c ≤ B^2 * hankel M k c) (p : ℝ[X]) :
    functional M ((X*p)*(X*p)) ≤ B^2 * functional M (p*p) := by
  obtain ⟨k,c,rfl⟩ := represent p
  have he := square M c 0
  simp only [pow_zero,mul_one,Nat.add_zero] at he
  rw [show X*polynomial c*(X*polynomial c) = polynomial c*polynomial c*X^2 by ring,
    square,he]
  exact hb k c

/-- The strict Hankel condition makes the moment pairing an inner product. -/
@[instance_reducible]
def momentCore (hp : ∀ k (c : Fin k → ℝ), c ≠ 0 → 0 < hankel M k c) :
    InnerProductSpace.Core ℝ ℝ[X] where
  inner p q := functional M (p*q)
  conj_inner_symm p q := by simp [mul_comm]
  re_inner_nonneg p := by
    change 0 ≤ functional M (p*p)
    by_cases h : p = 0
    · simp [h]
    exact (square_pos hp h).le
  add_left p q r := by simp only [add_mul,map_add]
  smul_left p q t := by simp only [smul_mul_assoc,map_smul,smul_eq_mul,starRingEnd_apply,
    star_trivial]
  definite p h := by
    by_contra hn
    exact (square_pos hp hn).ne' h

lemma core_inner (hp : ∀ k (c : Fin k → ℝ), c ≠ 0 → 0 < hankel M k c) (p q : ℝ[X]) :
    (momentCore hp).inner p q = functional M (p*q) := rfl

end
end MayerRatios.Threshold.Spectral
