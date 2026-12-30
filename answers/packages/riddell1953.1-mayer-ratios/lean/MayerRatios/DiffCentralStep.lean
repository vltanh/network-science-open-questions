module

public import MayerRatios.DiffDefs

@[expose] public section

namespace MayerRatios.Difference

private lemma previous (p : ℕ → ℝ) (n i : ℕ) :
    (i:ℝ) * (difference (i-1) p (n+1) - difference (i-1) p n) = i * difference i p n := by
  cases i <;> simp [difference]

/-- The three-term recurrence for differences includes the endpoints of the support. -/
lemma recurrence (t : ℝ) (k m n i : ℕ) :
    ((n:ℝ)-k+i+1) * difference (i+1) (weight t k m) n =
      (drift t k m n - 1 - (2+t)*i) * difference i (weight t k m) n -
        (1+t)*i * difference (i-1) (weight t k m) n := by
  induction i generalizing n with
  | zero =>
    simp only [difference,drift,Nat.cast_zero,mul_zero,zero_mul]
    linear_combination weight_step t k m n
  | succ i ih =>
    have h₀ := ih n
    have h₁ := ih (n+1)
    simp only [difference,Nat.cast_add_one,Nat.add_sub_cancel,drift] at h₀ h₁ ⊢
    linear_combination h₁ - h₀ - (1+t) * previous (weight t k m) n i

end MayerRatios.Difference
