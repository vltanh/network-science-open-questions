module

public import StrictExchange.Boundary

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

theorem overfill (bal : Balanced y (16 * size V)) :
    (#(R.selected y) : ℤ) * ((#(R.selected y) : ℤ) - h) ≤
      (size V : ℤ) * (R.errors y + dropped y) := by
  have bound : (#(R.selected y) : ℤ) ≤ (size V : ℤ) := by
    exact_mod_cast card_le_univ (R.selected y)
  have hc := R.capacity bal
  exact (mul_le_mul_of_nonneg_left (show (#(R.selected y) : ℤ) - h ≤ R.errors y + dropped y
    by omega) (Int.natCast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right bound (add_nonneg (R.errors_nn y) (dropped_nn y)))

/-- The entire capacity advantage of displacing anchors or making
    forbidden moves is charged to their loss. See `lem:penalty`. -/
theorem penalty (bal : Balanced y (16 * size V)) (aligned : Aligned y) :
    cost R.graph home - cost R.graph y ≤ 2 - 4 * R.errors y - (size V : ℤ) * dropped y := by
  have b : R.bonus y ≤ 1 := bit_le _
  rw [R.split_gain]
  have cross := R.contacts y
  rw [R.tally_credit] at cross
  linarith only [cross, b, R.overfill bal, R.boundary y, anchor_loss aligned,
    R.pair_count (R.selected y), R.holes_nn (R.selected y)]

/-- Every nonworse assignment has intact anchors and follows the
    designated cycle after alignment. See `lem:rigidity`. -/
theorem rigid (bal : Balanced y (16 * size V)) (aligned : Aligned y)
    (good : cost R.graph y ≤ cost R.graph home) : Fixed y ∧ R.errors y = 0 := by
  have three : 3 ≤ (size V : ℤ) := by exact_mod_cast R.big
  have charge := mul_le_mul_of_nonneg_right three (dropped_nn y)
  have a := R.penalty bal aligned
  have b := dropped_nn y
  have c := R.errors_nn y
  exact ⟨fixed_of_zero (by omega), by omega⟩

/-- Exact gain with fixed anchors and no forbidden moves.
    See `lem:exact`. -/
theorem exact_gain (fixed : Fixed y) (zero : R.errors y = 0) :
    cost R.graph home - cost R.graph y =
      2 * ((#(R.selected y) : ℤ) * ((#(R.selected y) : ℤ) - h) -
        R.holes (R.selected y) + R.bonus y) := by
  rw [R.split_gain, R.saving_fixed fixed, fixed_loss fixed, R.tally_credit, zero, zero_mul]
  linarith only [R.boundary_tight zero, R.pair_count (R.selected y)]

end Design

end StrictExchange
end
