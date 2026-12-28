module

public import ReplicaBalance.Defs

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace ReplicaBalance


open AddMonoidAlgebra

variable {k : ℕ}

lemma symm_iff (x : GroupRing k) :
    symmetric x ↔ domCongr ℝ ℝ (AddEquiv.neg (Fin k → ℤ)) x = x := by
  constructor
  · intro h
    ext a
    rw [coeff_domCongr]
    exact h a
  · intro h a
    have e := congrArg (fun p : GroupRing k => p.coeff a) h
    rw [coeff_domCongr] at e
    exact e

lemma symmetric.mul {x y : GroupRing k} (hx : symmetric x) (hy : symmetric y) :
    symmetric (x*y) := by
  rw [symm_iff, map_mul, (symm_iff x).mp hx, (symm_iff y).mp hy]

lemma symmetric.sub {x y : GroupRing k} (hx : symmetric x) (hy : symmetric y) :
    symmetric (x-y) := by
  rw [symm_iff, map_sub, (symm_iff x).mp hx, (symm_iff y).mp hy]

lemma symmetric.pow {x : GroupRing k} (hx : symmetric x) (m : ℕ) : symmetric (x^m) := by
  rw [symm_iff, map_pow, (symm_iff x).mp hx]

/-- Constant terms of symmetric squares are nonnegative. See `lem:collision`. -/
theorem collision {k : ℕ} {x : GroupRing k} (hx : symmetric x) :
    0 ≤ ct (x^2) := by
  rw [ct, sq, coeff_mul_apply_left, Finsupp.sum]
  apply Finset.sum_nonneg
  intro a _
  simp only [add_zero, hx a]
  exact mul_self_nonneg _

lemma square_mid {x y : GroupRing k} (hx : symmetric x) (hy : symmetric y) :
    2 * ct (x*y) ≤ ct (x^2) + ct (y^2) := by
  have h := collision (hx.sub hy)
  rw [show (x-y)^2 = x^2 + y^2 - (x*y + x*y) from by ring, ct, coeff_sub,
    coeff_add, coeff_add, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply] at h
  unfold ct
  linarith

lemma square_pow (x y : GroupRing k) (a b : ℕ) :
    (x^a * y^b)^2 = x^(2*a) * y^(2*b) := by
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 a, Nat.mul_comm 2 b]

/-- Successive differences of the even mixed constant terms are increasing. See `lem:comparison`. -/
theorem comparison {m k : ℕ} {w u : GroupRing k} (hw : symmetric w) (hu : symmetric u)
    (h : ct (w * u^(2*m-1)) = ct (u^(2*m))) : ct (u^(2*m)) ≤ ct (w^(2*m)) := by
  by_cases hm : m = 0
  · subst m
    simp
  let L (j : ℕ) := ct (w^(2*j) * u^(2*(m-j)))
  have he : L 0 = ct (u^(2*m)) := by simp [L]
  have hstep (j : ℕ) (hj : j < m) : L j ≤ L (j+1) := by
    induction j with
    | zero =>
      have a := square_mid (hu.pow m) (hw.mul (hu.pow (m-1)))
      rw [show u^m * (w * u^(m-1)) = w * u^(2*m-1) from by
          rw [mul_left_comm, ← pow_add, show m+(m-1) = 2*m-1 from by omega],
        h, ← pow_mul, Nat.mul_comm m 2, mul_pow w, ← pow_mul, Nat.mul_comm (m-1) 2] at a
      rw [he]
      change _ ≤ ct (w^2 * u^(2*(m-1)))
      linarith
    | succ i ih =>
      have a := square_mid ((hw.pow i).mul (hu.pow (m-i)))
        ((hw.pow (i+2)).mul (hu.pow (m-(i+2))))
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add,
        show i+(i+2) = 2*(i+1) from by omega,
        show m-i+(m-(i+2)) = 2*(m-(i+1)) from by omega,
        square_pow, square_pow] at a
      change 2 * L (i+1) ≤ L i + L (i+2) at a
      have := ih (by omega)
      change L (i+1) ≤ L (i+2)
      linarith
  have hmono (i : ℕ) (hi : i ≤ m) : L 0 ≤ L i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact le_trans (ih (by omega)) (hstep i hi)
  have ht := hmono m le_rfl
  simpa [L] using ht

end ReplicaBalance
