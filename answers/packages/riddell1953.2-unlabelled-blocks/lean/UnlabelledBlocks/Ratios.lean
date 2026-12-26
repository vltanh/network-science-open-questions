module

public import UnlabelledBlocks.Pairs

/-! Exact bounds for the coefficient shifts and changes of order in the orbit sum. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

variable {N m s n a b : ℕ}

/-- Cost of selecting s edges before choosing the remaining m minus s edges. -/
theorem choose_shift (hs : s ≤ m) (hm : m < N) :
    (N.choose (m - s) : ℝ) ≤ N.choose m * ((m : ℝ) / (N - (m : ℝ))) ^ s := by
  have hpos : 0 < (N : ℝ) - m := by exact sub_pos.mpr (by exact_mod_cast hm)
  induction s with
  | zero => simp
  | succ s ih =>
    have hm' : m - s = m - (s+1) + 1 := by omega
    let t := m - (s+1)
    have ht : t + 1 ≤ m := by omega
    calc
      _ ≤ (N.choose (m-s) : ℝ) * ((m : ℝ) / (N - (m : ℝ))) := by
        rw [← mul_div_assoc, le_div_iff₀ hpos, hm']
        change (N.choose t : ℝ) * _ ≤ (N.choose (t+1) : ℝ) * _
        calc
          _ ≤ (N.choose t : ℝ) * (N - t : ℕ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [Nat.cast_sub (by omega)]
            exact sub_le_sub_left (by exact_mod_cast (show t ≤ m by omega)) _
          _ = (N.choose (t+1) : ℝ) * (t + 1 : ℕ) := by
            exact_mod_cast (Nat.choose_succ_right_eq N t).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)
      _ ≤ _ := by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)

/-- Estimate a binomial ratio by a power without replacing falling factorials
by ordinary powers in the denominator. -/
theorem choose_dilation (hm : m ≤ b) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hab : (a : ℝ) ≤ b * x) :
    (a.choose m : ℝ) ≤ b.choose m * x ^ m := by
  have h : (a.descFactorial m : ℝ) ≤ b.descFactorial m * x ^ m := by
    simp only [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have he : x ^ m = ∏ _i ∈ range m, x := by rw [prod_const, card_range]
    rw [he, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => by positivity) ?_
    intro i hi
    by_cases ha : i ≤ a
    · have hb : i ≤ b := (mem_range.mp hi).le.trans hm
      rw [Nat.cast_sub ha, Nat.cast_sub hb, sub_mul]
      exact sub_le_sub hab (mul_le_of_le_one_right (by positivity) hx')
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
      positivity
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul, mul_assoc] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast m.factorial_pos)

/-- Removing one available vertex in the labelled comparison. -/
theorem labelled_step (hn : 2 ≤ n) (hm : m ≤ n.choose 2) :
    labelledWeight (n-1) m ≤
      labelledWeight n m * n * Real.exp (-2 * m / (n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2 : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := (n - 2 : ℝ) / n
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr h2) hn'.le
  have hx' : x ≤ 1 := (div_le_one hn').mpr (by linarith)
  have hab : ((n-1).choose 2 : ℝ) ≤ n.choose 2 * x := by
    apply le_of_eq
    unfold x
    rw [← mul_div_assoc, eq_div_iff hn'.ne']
    have hi := Nat.choose_mul_succ_eq (n-1) 2
    rw [Nat.sub_add_cancel (by omega)] at hi
    have hi' := congrArg (Nat.cast : ℕ → ℝ) hi
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_ofNat] at hi'
    exact hi'
  have hexp : x ^ m ≤ Real.exp (-2 * m / (n : ℝ)) := by
    rw [show -2 * (m : ℝ) / n = m * (-2 / (n : ℝ)) by ring, Real.exp_natCast_mul]
    have he : x = -2 / (n : ℝ) + 1 := by unfold x; field_simp; ring
    exact pow_le_pow_left₀ hx (he.le.trans (Real.add_one_le_exp _)) _
  have hfac : n.factorial = n * (n-1).factorial := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using Nat.factorial_succ (n-1)
  have hw : labelledWeight n m * n =
      ((n.choose 2).choose m : ℝ) / (n-1).factorial := by
    rw [labelledWeight, hfac, Nat.cast_mul]
    field_simp
  rw [hw, labelledWeight, div_mul_eq_mul_div]
  refine (div_le_div_iff_of_pos_right (by exact_mod_cast (n-1).factorial_pos)).mpr ?_
  exact (choose_dilation hm hx hx' hab).trans (mul_le_mul_of_nonneg_left hexp (by positivity))

end

end UnlabelledBlocks
