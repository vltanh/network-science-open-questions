module

public import QuadrangleLift.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace QuadrangleLift

private lemma choose_scale (n y : ℕ) (hn : 0 < n) :
    (n.choose y : ℝ) * ((y : ℝ) / n) ^ y ≤ (3 : ℝ) ^ y := by
  calc
    _ ≤ ((n : ℝ) ^ y / y.factorial) * ((y : ℝ) / n) ^ y :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div y n) (by positivity)
    _ = (y : ℝ) ^ y / y.factorial := by
      rw [div_pow, div_mul_div_comm, mul_comm (y.factorial : ℝ), mul_div_mul_left _ _
        (by positivity : (n : ℝ) ^ y ≠ 0)]
    _ ≤ Real.exp y := Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = Real.exp 1 ^ y := by simp
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

/-- Each term of the union bound decays geometrically. See `lem:term`. -/
theorem term (n d a b t T : ℕ) (hn : 0 < n) (hab : d = a + b) (ht : t ≤ T)
    (hc : 4 * n * 3 ^ a * (a * T) ^ b ≤ n ^ b) :
    (n.choose t : ℝ) * n.choose (a * t) * (((a * t : ℕ) : ℝ) / n) ^ (d * t) ≤
      (1 / 4 : ℝ) ^ t := by
  let u := ((a * t : ℕ) : ℝ) / n
  have ht' : 4 * n * 3 ^ a * (a * t) ^ b ≤ n ^ b := by
    apply le_trans _ hc
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) b)
  have hu : 0 ≤ u := by unfold u; positivity
  have hb : (n : ℝ) * 3 ^ a * u ^ b ≤ 1 / 4 := by
    unfold u
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_comm _ (4 : ℝ), ← mul_assoc, ← mul_assoc, one_mul]
    exact_mod_cast ht'
  have h1 : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
  calc
    _ = (n.choose t : ℝ) * ((n.choose (a * t) : ℝ) * u ^ (a * t)) * u ^ (b * t) := by
      rw [hab, add_mul, pow_add]
      unfold u
      ring
    _ ≤ (n : ℝ) ^ t * 3 ^ (a * t) * u ^ (b * t) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul h1 (choose_scale _ _ hn) (by positivity) (by positivity)
    _ = ((n : ℝ) * 3 ^ a * u ^ b) ^ t := by rw [mul_pow, mul_pow, pow_mul, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hb t

end QuadrangleLift
