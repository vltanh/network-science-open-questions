module

public import CutFactors.Weights

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutFactors

variable {V : Type} [Fintype V]

private theorem beyond (a x : ℕ) (ha : a < x) (hx : 7 ≤ x) :
    height a x = 3 * (↑(a-1) : ℤ) * x + if 3 ≤ a then bonus x else 0 := by
  unfold height
  rw [levels, min_eq_left (by omega : a - 1 ≤ x - 1)]
  split_ifs <;> omega

private theorem pair_cast (x : ℕ) : (pair x : ℤ) = (x : ℤ) * (x - 1) := by
  by_cases h : x = 0
  · simp [h, pair]
  · simp [pair, Nat.cast_sub (show 1 ≤ x by omega)]

private theorem tail (a d : ℕ) (hd : a < d) (h7 : 7 ≤ d) :
    height a (a+d) - height a d ≤ 4 * (pair a : ℤ) := by
  rw [beyond a (a+d) (by omega) (by omega), beyond a d hd h7]
  have e : 3 * (↑(a-1) : ℤ) * (↑(a+d) : ℤ) - 3 * (↑(a-1) : ℤ) * d =
      3 * (pair a : ℤ) := by
    simp only [pair, Nat.cast_mul, Nat.cast_add]
    ring
  split
  · rename_i ha
    have h1 := bonus_range (a+d)
    have h2 := bonus_range d
    have h3 : 2 * (a : ℤ) ≤ pair a := by
      rw [pair_cast]
      have : (3 : ℤ) ≤ a := by omega
      nlinarith
    omega
  · omega

private theorem small : ∀ a d : Fin 7,
    height a.val (a.val+d.val) - height a.val d.val ≤ 4 * (pair a.val : ℤ) := by
  decide

/-- The total loss in layers through a is bounded by four times the ordered pair count. See `lem:height`. -/
theorem height_loss (a d : ℕ) :
    height a (a+d) - height a d ≤ 4 * (pair a : ℤ) := by
  by_cases ha : 7 ≤ a
  · by_cases hd : a < d
    · exact tail a d hd (by omega)
    by_cases h : d = 0
    · subst d
      unfold height
      rw [Nat.add_zero, weight_total a (a-1) le_rfl, weight_total 0 (a-1) (by omega)]
      rw [show (pair 0 : ℤ) = 0 from rfl]
      omega
    rw [beyond a (a+d) (by omega) (by omega)]
    unfold height
    rw [weight_total d (a-1) (by omega), ite_eq_left (by omega : 3 ≤ a),
      pair_cast, pair_cast, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    have h1 : 3 * bonus (a+d) ≤ 2 * (a : ℤ) := by
      have := bonus_range (a+d)
      omega
    have h2 : (7 : ℤ) ≤ a := by omega
    nlinarith [sq_nonneg ((a : ℤ) - 2*d), mul_nonneg (show (0 : ℤ) ≤ a by omega)
      (show (0 : ℤ) ≤ 3*(a : ℤ)-20 by omega)]
  · by_cases hd : 7 ≤ d
    · exact tail a d (by omega) hd
    · exact small ⟨a, by omega⟩ ⟨d, by omega⟩

end CutFactors
