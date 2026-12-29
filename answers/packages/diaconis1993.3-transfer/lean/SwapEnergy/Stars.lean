module

public import SwapEnergy.Swaps

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwapEnergy

variable {V : Type}

variable [Fintype V]

private theorem gram (f : Config V → ℝ) (w : V) (a : V → ℝ) :
    2 * (∑ x, (∑ i, a i * diff f w i x)^2) =
    2 * (∑ i, a i) * row a (energy f w) + 2 * row (fun i => a i ^ 2) (energy f w) -
      pair (energy f) a a := by
  let e := energy f
  have h : ∀ i j, (∑ x, 2 * (a i * diff f w i x * (a j * diff f w j x))) =
      a i * e w i * a j + a i * (a j * e w j) - a i * a j * e i j +
      (if i = j then 2 * (a i^2 * e w i) else 0) := by
    intro i j
    trans a i * a j * (2 * ∑ x, diff f w i x * diff f w j x)
    · rw [mul_sum, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [correlation]
    dsimp [e]
    by_cases he : i = j
    · subst j
      simp only [ite_true]
      ring
    rw [ite_eq_right he, ite_eq_right he]
    ring
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  conv => lhs; arg 2; ext i; rw [sum_comm]
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_ite_eq,
    mem_univ, ite_true, row, pair, e]
  ring

/-- A nonnegative square controls any signed weights. See `lem:square`. -/
theorem square {V : Type} [Fintype V] (f : Config V → ℝ) (w : V) (a : V → ℝ)
    (q : ℝ) (hf : UnitMass f) :
    2 * (2*q - ∑ i, a i) * row a (energy f w) + pair (energy f) a a ≤
      2 * q^2 + 2 * row (fun i => a i ^ 2) (energy f w) := by
  let s := fun x => ∑ i, a i * diff f w i x
  have h : (∑ x, f x * s x) = row a (energy f w) := by
    simp only [s, row, energy, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have p : 0 ≤ (∑ x, (q^2 * f x^2 - 2*q*(f x * s x) + (s x)^2)) := by
    apply sum_nonneg
    intro x _
    nlinarith only [sq_nonneg (q*f x - s x)]
  unfold UnitMass at hf
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hf, h] at p
  unfold s at p
  linarith only [p, gram f w a]

theorem pair_nn (f : Config V → ℝ) (a : V → ℝ) (hn : ∀ i, 0 ≤ a i) :
    0 ≤ pair (energy f) a a :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hn i) (hn j)) (energy_nn f i j)

theorem moments (v a : V → ℝ) (c : ℝ) (hv : ∀ i, 0 ≤ v i)
    (hn : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ c) :
    row (fun i => a i ^ 2) v ≤ c * row a v := by
  unfold row
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  dsimp only
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ha i) (hn i)) (hv i)

/-- The weighted star estimate of Anshu, Gosset and Morenz. See `lem:star`. -/
theorem star {V : Type} [Fintype V] (f : Config V → ℝ) (w : V) (a : V → ℝ)
    (c : ℝ) (hf : UnitMass f) (hc : 0 < c) (hn : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ c) :
    row a (energy f w) ≤ (∑ i, a i) + c := by
  have h := square f w a ((∑ i, a i) + c) hf
  have hq : 0 < (∑ i, a i) + c := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => hn i) hc
  apply le_of_mul_le_mul_left _ hq
  linarith only [h, pair_nn f a hn, moments _ a c (energy_nn f w) hn ha]

end SwapEnergy
