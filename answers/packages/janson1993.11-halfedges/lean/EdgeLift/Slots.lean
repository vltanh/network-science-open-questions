module

public import EdgeLift.Defs

@[expose] public section
open PowerSeries
open scoped Classical
noncomputable section

namespace EdgeLift


private theorem blockDiff :
    derivative block = block + C (1/2 : ℝ) * X^2 := by
  ext n
  rw [coeff_derivative, map_add, coeff_C_mul, coeff_X_pow, block, coeff_mk, coeff_mk]
  rcases n with _|_|_|n
  · norm_num
  · norm_num
  · norm_num [Nat.factorial]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.factorial_succ]
    push_cast
    field_simp
    ring

private theorem blockPowDiff (v : ℕ) :
    derivative (block ^ (v+1)) = C (v+1 : ℝ) *
      (block ^ (v+1) + C (1/2 : ℝ) * (X^2 * block^v)) := by
  rw [derivative_pow, blockDiff, Nat.add_sub_cancel, pow_succ, map_add, map_one, map_natCast]
  push_cast
  ring

/-- An additional slot either joins a block or completes a new triple. See `lem:insert`. -/
theorem insertSlot (v n : ℕ) :
    slots (v+1) (n+1) = (v+1 : ℝ) * slots (v+1) n +
      n * (n - 1 : ℝ) / 2 * slots v (n-2) := by
  have hp := congrArg (coeff n) (blockPowDiff v)
  rw [coeff_derivative, coeff_C_mul, map_add, coeff_C_mul, coeff_X_pow_mul'] at hp
  unfold slots
  rw [Nat.factorial_succ n]
  push_cast
  rw [show (n+1:ℝ) * n.factorial * coeff (n+1) (block ^ (v+1)) =
    n.factorial * (coeff (n+1) (block ^ (v+1)) * (n+1)) by ring, hp]
  rw [Nat.factorial_succ v]
  push_cast
  rcases n with _|_|n
  · norm_num
    field_simp
  · norm_num
    field_simp
  · rw [ite_eq_left (by omega), Nat.factorial_succ (n+1), Nat.factorial_succ n]
    push_cast
    field_simp
    ring

private theorem blockBasis : block = C (1/6 : ℝ) * (X^3 * basis) := by
  ext n
  rw [block, coeff_mk, coeff_C_mul, coeff_X_pow_mul', basis, coeff_mk]
  by_cases h : n < 3
  · simp [h, Nat.not_le.mpr h]
  rw [ite_eq_right h, ite_eq_left (by omega), Nat.sub_add_cancel (by omega)]
  ring

/-- Recover normalized deficiency values from the labelled slot coefficients. See `lem:normalize`. -/
theorem normalize (v d : ℕ) :
    slots v (3*v+d) =
      ((3*v+d).factorial : ℝ) * polyVal v d / (6^v * 4^d * (v.factorial : ℝ)) := by
  unfold slots polyVal
  rw [blockBasis, mul_pow, mul_pow, ← pow_mul, ← map_pow, coeff_C_mul,
      Nat.add_comm (3*v) d, coeff_X_pow_mul, div_pow, one_pow]
  field_simp

/-- Advance the excess by one half in the polynomial normalization. See `thm:halfstep`. -/
theorem halfStep (v d : ℕ) :
    (3 * (v+1) + (d+1) : ℝ) * polyVal (v+1) (d+1) =
      (v+1 : ℝ) * (3 * polyVal v (d+1) + 4 * polyVal (v+1) d) := by
  have hp := insertSlot v (3 * (v+1) + d)
  rw [show 3 * (v+1) + d - 2 = 3*v + (d+1) by omega, Nat.add_assoc (3*(v+1)) d 1,
    normalize, normalize, normalize] at hp
  rw [show 3*(v+1)+(d+1) = (3*v+(d+1))+3 by omega,
      show 3*(v+1)+d = (3*v+(d+1))+2 by omega,
      Nat.factorial_succ (3*v+(d+1)+2), Nat.factorial_succ (3*v+(d+1)+1),
      Nat.factorial_succ (3*v+(d+1)), Nat.factorial_succ v, pow_succ, pow_succ] at hp
  push_cast at hp
  rw [show (3*(v:ℝ)+(d+1)+2+1) = 3*(v+1)+(d+1) by ring] at hp
  field_simp at hp
  apply mul_left_cancel₀ (show ((3*v+(d+1)+1)*(3*v+(d+1)+2)*2 : ℝ) ≠ 0 by positivity)
  linarith only [hp]

end EdgeLift
