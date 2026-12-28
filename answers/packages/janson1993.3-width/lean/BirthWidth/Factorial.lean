module

public import BirthWidth.Determinants

@[expose] public section
open Finset Filter Function Real Topology Matrix
open scoped Classical
noncomputable section

namespace BirthWidth


lemma binomial (m j : ℕ) (hj : 0 < j) (hm : j < m) : m ≤ m.choose j := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    obtain _|j := j
    · contradiction
    by_cases h : j = 0
    · rw [h, Nat.choose_one_right]
    rw [Nat.choose_succ_succ]
    exact Nat.add_le_add (ih j (Nat.pos_of_ne_zero h) (by omega))
      (Nat.choose_pos (by omega))

lemma pairBound (m : ℕ) :
    ∑ j ∈ range (m+1), (j.factorial : ℝ) * (m-j).factorial ≤ 3 * m.factorial := by
  obtain _|m := m
  · norm_num
  have he (j : ℕ) (hj : j < m) :
      ((j+1).factorial : ℝ) * (m+1-(j+1)).factorial ≤
        (m+1).factorial / ((m+1:ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity), mul_comm _ ((m+1:ℕ):ℝ), ← mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_right (m+1-(j+1)).factorial
      (Nat.mul_le_mul_right (j+1).factorial (binomial (m+1) (j+1)
        (by omega) (by omega)))).trans_eq
        (Nat.choose_mul_factorial_mul_factorial (by omega))
  have hs : ∑ j ∈ range m, ((j+1).factorial : ℝ) * (m+1-(j+1)).factorial ≤
      (m+1).factorial := by
    refine (sum_le_sum (fun j hj => he j (mem_range.mp hj))).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc]
    rw [div_le_iff₀ (by positivity), mul_comm ((m+1).factorial:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) (by positivity)
  rw [sum_range_succ, sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]
  linarith

/-- Convolution bound for arbitrary numbers of terminal components. See `lem:factorial`. -/
theorem factorialBound (k m : ℕ) :
    factorialMass k m ≤ 3^k * (m.factorial : ℝ) := by
  induction k generalizing m with
  | zero => simp [factorialMass]
  | succ k ih =>
    rw [factorialMass]
    calc
      _ ≤ ∑ j ∈ range (m+1), 3^k * ((j.factorial : ℝ) * (m-j).factorial) := by
        apply sum_le_sum
        intro j _
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum, pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (pairBound _) (by positivity)

/-- Exact finite difference at or above the width. See `lem:difference`. -/
theorem scaleDelta (l n : ℕ) (hn : l ≤ n) :
    scale l n - scale l (n+1) = l * ((n-l).factorial : ℝ) / (n+1).factorial := by
  unfold scale
  rw [show n+1-l = n-l+1 by omega, Nat.factorial_succ (n-l), Nat.factorial_succ n]
  push_cast [Nat.cast_sub hn]
  have hf : 0 < (n.factorial : ℝ) := by positivity
  field_simp
  ring

/-- Asymptotic normalization of the factorial ratio. See `lem:scale`. -/
theorem scaleLimit (l : ℕ) :
    Tendsto (fun n : ℕ => scale l n * (n : ℝ)^l) atTop (𝓝 1) := by
  induction l with
  | zero =>
    have he (n : ℕ) : scale 0 n * (n : ℝ)^0 = 1 := by
      simp [scale, div_self (show (n.factorial : ℝ) ≠ 0 by positivity)]
    simp_rw [he]
    exact tendsto_const_nhds
  | succ l ih =>
    have hi : Tendsto (fun n : ℕ => ((n:ℝ) - l)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-(l:ℝ))
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hh := ih.mul ((hi.const_mul (l:ℝ)).const_add 1)
    rw [mul_zero, add_zero, mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop l] with n hn
    have hp : (0:ℝ) < (n:ℝ)-l := sub_pos.mpr (by exact_mod_cast hn)
    have hf : 0 < (n.factorial : ℝ) := by positivity
    have h : (n-l).factorial = (n-l) * (n-(l+1)).factorial := by
      conv => lhs; rw [show n-l = n-(l+1)+1 by omega, Nat.factorial_succ]
      rw [show n-(l+1)+1 = n-l by omega]
    simp only [scale, h, Nat.cast_mul, Nat.cast_sub hn.le]
    field_simp
    ring

end BirthWidth
