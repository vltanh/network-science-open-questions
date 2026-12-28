module

public import CutFactors.Sharp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutFactors

variable {V : Type} [Fintype V]

private theorem bonus_small (x : ℕ) (h : x ≤ 2) : bonus x = 0 := by
  unfold bonus
  split <;> omega

theorem bonus_range (x : ℕ) : 0 ≤ bonus x ∧ 3 * bonus x ≤ x ∧ (x : ℤ) ≤ 3 * bonus x + 5 := by
  unfold bonus
  split <;> omega

private theorem bonus_add (x y : ℕ) (hx : 3 ≤ x) (hy : 3 ≤ y) :
    bonus x + bonus y ≤ bonus (x+y) := by
  unfold bonus
  split_ifs <;> omega

theorem below (t x : ℕ) (h : x < t + 2) : weight t x = 0 := by
  unfold weight layer
  by_cases h1 : t = 1
  · rw [bonus_small x (by omega)]
    split_ifs <;> omega
  · split_ifs <;> omega

private theorem large_index (t x : ℕ) (h : 3 ≤ t) (hx : t+2 ≤ x) :
    weight t x ≤ 3*x ∧ 0 ≤ weight t x ∧ (t+2 < x → weight t x = 3*x) := by
  have := bonus_range x
  unfold weight layer
  split_ifs <;> omega

/-- Each corrected weight is nonnegative and superadditive. See `lem:super`. -/
theorem weight_add (t x y : ℕ) :
    0 ≤ weight t x ∧ weight t x + weight t y ≤ weight t (x + y) := by
  by_cases h : t = 0
  · subst t
    have u : ∀ z, weight 0 z = 3 * (layer z 0 : ℤ) - (if z = 3 then 1 else 0) := by
      intro z
      simp [weight]
      omega
    rw [u, u, u]
    unfold layer
    split_ifs <;> omega
  by_cases h1 : t = 1
  · subst t
    have u : ∀ z, weight 1 z = 3 * (layer z 1 : ℤ) + bonus z := by
      intro z
      simp [weight]
      omega
    rw [u, u, u]
    by_cases x0 : x = 0
    · subst x
      simp [layer, bonus_small 0 (by decide)]
    by_cases y0 : y = 0
    · subst y
      simp [layer, bonus_small 0 (by decide)]
      have := bonus_range x
      split <;> omega
    have := bonus_range (x+y)
    have := bonus_range x
    have := bonus_range y
    have h₁ := bonus_add x y
    have h₂ := bonus_small x
    have h₃ := bonus_small y
    unfold layer
    split_ifs <;> omega
  by_cases h2 : t = 2
  · subst t
    have u : ∀ z, weight 2 z = 3 * (layer z 2 : ℤ) - (if z = 6 then 2 else 0) := by
      intro z
      simp [weight]
      omega
    rw [u, u, u]
    unfold layer
    split_ifs <;> omega
  have hx := large_index t x (by omega)
  have hy := large_index t y (by omega)
  have hxy := large_index t (x+y) (by omega)
  by_cases x0 : x = 0
  · simp [x0, below t 0 (by omega)]
  by_cases y0 : y = 0
  · simp [y0, below t 0 (by omega)]
    have := below t x
    omega
  have := below t (x+y)
  have := below t x
  have := below t y
  omega

theorem levels (x N : ℕ) :
    ∑ t ∈ range N, weight t x = 3 * (min N (x-1) : ℕ) * (x : ℤ) -
      (if 0 < N then (if x = 3 then 1 else 0) else 0) +
      (if 1 < N then bonus x else 0) -
      (if 2 < N then (if x = 6 then 2 else 0) else 0) -
      (if x - 2 < N then (if 7 ≤ x then bonus x else 0) else 0) := by
  simp only [weight, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← Nat.cast_sum,
    sum_ite_eq', mem_range, layer_sum, Nat.cast_mul, mul_assoc]

/-- The corrected layers recover three times the ordered pair count. See `lem:total`. -/
theorem weight_total (x N : ℕ) (h : x - 1 ≤ N) :
    ∑ t ∈ range N, weight t x = 3 * (pair x : ℤ) := by
  rw [levels, min_eq_right h, pair, mul_assoc, Nat.cast_mul, mul_comm (x : ℤ)]
  by_cases h1 : x ≤ 6
  · unfold bonus
    split_ifs <;> omega
  · split_ifs <;> omega

end CutFactors
