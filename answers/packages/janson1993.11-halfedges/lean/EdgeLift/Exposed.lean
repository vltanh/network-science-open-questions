module

public import EdgeLift.Calculus

@[expose] public section
open PowerSeries
open scoped Classical
noncomputable section

namespace EdgeLift


/-- Project iterated half derivatives onto ordinary edge powers. See `thm:exposed`. -/
theorem exposed (v m h : ℕ) :
    (half^[h] (lift v)) (2*m) / 2^m = opened v m h := by
  rw [shifted, weight, opened]
  push_cast
  rw [show 2 * (m:ℝ)/2 = m by ring, Real.Gamma_nat_eq_factorial]
  field_simp

/-- Attach one more exposed end, allowing two old ends to form a triple with it. See `thm:endpoint`. -/
theorem endpoint (v m h : ℕ) :
    opened (v+1) m (h+1) = (v+1 : ℝ) * opened (v+1) m h +
      (if m = 0 then 0 else (m + h - 1/2 : ℝ) * opened v (m-1) h) +
      h * (h - 1 : ℝ) / 2 * opened v m (h-2) := by
  unfold opened
  rw [← Nat.add_assoc (2*m), insertSlot]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, ite_true]
    ring
  | succ m =>
    rw [ite_eq_right (by omega), Nat.succ_sub_one, Nat.factorial_succ, pow_succ,
        show 2 * (m+1) + h - 2 = 2*m+h by omega]
    push_cast
    rcases h with _|_|h
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
    · rw [show 2*(m+1)+(h+1+1-2) = 2*m+(h+1+1) by omega]
      push_cast
      field_simp
      ring

/-- Pairing named ends gives an oriented edge. See `thm:splice`. -/
theorem splice (v m h : ℕ) :
    opened v m (h+2) = 2 * (m+1 : ℝ) * opened v (m+1) h := by
  unfold opened
  rw [show 2*m+(h+2) = 2*(m+1)+h by omega, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

end EdgeLift
