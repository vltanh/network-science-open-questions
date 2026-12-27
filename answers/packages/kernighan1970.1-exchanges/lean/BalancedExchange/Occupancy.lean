module

public import BalancedExchange.Matching

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [Fintype B]

def spread (x y : ℕ) : ℝ :=
  charge ((x : ℤ) - y) ((x : ℤ) - y)

theorem factorial_nonneg (z : ℤ) : 0 ≤ (z : ℝ) * ((z : ℝ) - 1) := by
  by_cases sign : z ≤ 0
  · have h : (z : ℝ) ≤ 0 := by exact_mod_cast sign
    exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
  · have h : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    exact mul_nonneg (by linarith) (by linarith)

theorem spread_nonneg (x y : ℕ) : 0 ≤ spread x y := factorial_nonneg |(x : ℤ) - y|

theorem spread_comm (x y : ℕ) : spread x y = spread y x := by
  unfold spread charge
  rw [abs_sub_comm]

theorem compare_spread {x y l : ℕ} (low : l ≤ x) :
    (x : ℝ) ^ 2 - y ^ 2 ≤
      spread x l + (2 * (l : ℝ) + 1) * ((x : ℝ) - y) := by
  unfold spread charge
  rw [abs_of_nonneg (show 0 ≤ (x : ℤ) - l by omega)]
  have base := factorial_nonneg ((y : ℤ) - l)
  simp only [Int.cast_sub, Int.cast_natCast] at base ⊢
  linarith

/-- A cluster's possible saving is at most the sum of its spreads over
    unordered pairs of labels. See `lem:occupancy`. -/
theorem occupancy [Nonempty B] (x y : B → ℕ)
    (same : (∑ i, (x i : ℝ)) = ∑ i, (y i : ℝ)) :
    2 * ((∑ i, (x i : ℝ)^2) - ∑ i, (y i : ℝ)^2) ≤ ∑ i, ∑ j, spread (x i) (x j) := by
  classical
  obtain ⟨l, hl, low⟩ := univ.exists_min_image x univ_nonempty
  have gap := sum_le_sum (s := univ) (f := fun i => (x i : ℝ)^2 - (y i : ℝ)^2)
    (fun i hi => compare_spread (y := y i) (low i hi))
  rw [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, sum_sub_distrib,
    same, sub_self, mul_zero, add_zero] at gap
  have row (i : B) : spread (x i) (x l) + (if i = l then ∑ j, spread (x j) (x l) else 0)
      ≤ ∑ j, spread (x i) (x j) := by
    by_cases e : i = l
    · subst i
      have self : spread (x l) (x l) = 0 := by simp [spread, charge]
      rw [ite_eq_left rfl, self, zero_add]
      exact sum_le_sum fun j _ => (spread_comm _ _).le
    · rw [ite_eq_right e, add_zero]
      exact single_le_sum (f := fun j => spread (x i) (x j)) (fun _ _ => spread_nonneg _ _) hl
  have total := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left hl] at total
  linarith

end BalancedExchange
