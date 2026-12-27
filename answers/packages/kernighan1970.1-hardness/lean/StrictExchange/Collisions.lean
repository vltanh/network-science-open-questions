module

public import StrictExchange.Sharp

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

theorem slice_le (y : Plan V k) {i j : Fin k} (ne : i ≠ j) :
    slice y i j ≤ dropped y := by
  refine le_trans ?_ (anchor_departures y i)
  exact sum_le_sum fun a _ => bit_imp fun h e => ne (e.symm.trans h)

theorem collision_loss (y : Plan V k) :
    (15 * (size V : ℤ) - dropped y) * dropped y ≤ anchorLoss y := by
  conv_lhs => rhs; unfold dropped
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases e : misplaced y a
  · rw [loss_row, bit_yes e, mul_one]
    exact sub_le_sub_left (slice_le y (Ne.symm e)) _
  · rw [bit_no e, mul_zero]
    exact sum_nonneg fun _ _ => bit_nn _

/-- A displaced anchor meets at most L anchors from its own clique
    at the new label. The bound holds without alignment.
    See `lem:collision`. -/
theorem collision_penalty (bal : Balanced y (16 * size V)) :
    cost R.graph home - cost R.graph y ≤
      2 - 4 * R.errors y - (9 * (size V : ℤ) - dropped y) * dropped y := by
  have b : R.bonus y ≤ 1 := bit_le _
  rw [R.split_gain]
  have cross := R.contacts y
  rw [R.tally_credit] at cross
  linarith only [cross, b, R.overfill bal, R.boundary y, collision_loss y,
    R.pair_count (R.selected y), R.holes_nn (R.selected y)]

/-- Displacing even one anchor after alignment costs at least
    9N − 3 ordered units. See `lem:near-fixed`. -/
theorem near_fixed (bal : Balanced y (16 * size V)) (aligned : Aligned y)
    (near : cost R.graph y < cost R.graph home + 9 * (size V : ℤ) - 3) : Fixed y := by
  have three : 3 ≤ (size V : ℤ) := by exact_mod_cast R.big
  have a := R.penalty bal aligned
  have c := R.errors_nn y
  have small : dropped y < 9 := by
    by_contra! large
    have := mul_le_mul_of_nonneg_left large (Int.natCast_nonneg (size V))
    linarith
  apply fixed_of_zero
  by_contra nonzero
  have nn := dropped_nn y
  have strong := mul_nonneg (show 0 ≤ dropped y - 1 by omega)
    (show 0 ≤ 9 * (size V : ℤ) - 1 - dropped y by omega)
  linarith only [strong, c, R.collision_penalty bal, near]

end Design

end StrictExchange
end
