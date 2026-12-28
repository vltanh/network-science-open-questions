module

public import ExcessFraction.Cuts

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcessFraction


private theorem energy (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ((pair x m).1)^2 + (1-x) * ((pair x m).2)^2 = 1 := by
  induction m with
  | zero => simp [pair]
  | succ m ih =>
    rw [pair]
    calc
      _ = ((Real.sqrt x)^2 + (1-x)) *
          (((pair x m).1)^2 + (1-x)*((pair x m).2)^2) := by dsimp; ring
      _ = 1 := by rw [Real.sq_sqrt hx, ih]; ring

private theorem height (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hu : x < 1) :
    |(pair x m).2| ≤ m := by
  induction m with
  | zero => simp [pair]
  | succ m ih =>
    have e := energy m x hx
    have h : |(pair x m).1| ≤ 1 := by
      have h₁ : 0 ≤ (1-x)*((pair x m).2)^2 := mul_nonneg (by linarith) (sq_nonneg _)
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((pair x m).1 - 1), sq_nonneg ((pair x m).1 + 1)]
    have hs : |Real.sqrt x| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [Real.sq_sqrt hx]
    rw [pair, Nat.cast_succ]
    dsimp
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_comm (m:ℝ)]
    exact add_le_add h ((mul_le_mul hs ih (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- The normalized residual lies below both elementary envelopes. See `lem:fejer`. -/
theorem fejer (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    0 ≤ residual m x ∧ residual m x ≤ (m:ℝ)^2 ∧
    (1-x) * residual m x ≤ 1 := by
  have h := height m x hx hx'
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h₂
  exact ⟨sq_nonneg _, h₂, by unfold residual; nlinarith [energy m x hx, sq_nonneg ((pair x m).1)]⟩

private theorem recurrence (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    residual (m+2) x = (4*x-2)*residual (m+1) x - residual m x + 2 := by
  have aux (x t a b : ℝ) (ht : t^2 = x) (he : a^2 + (1-x)*b^2=1) :
      (t*a - (1-x)*b + t*(a+t*b))^2 = (4*x-2)*(a+t*b)^2 - b^2 + 2 := by
    subst x
    linear_combination 2 * he
  unfold residual
  rw [pair, pair]
  exact aux _ _ _ _ (Real.sq_sqrt hx) (energy m x hx)

theorem test_rec (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hu : x < 1) :
    test (m+2) x = (4*x-2)*test (m+1) x - test m x + 4*((m:ℝ)+1)^2 := by
  unfold test
  rw [recurrence m x hx]
  push_cast
  have h : 1-x ≠ 0 := sub_ne_zero.mpr hu.ne'
  field_simp
  ring

end ExcessFraction
