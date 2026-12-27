module

public import StrictExchange.Majorities

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k : ℕ} {y : Plan V k}

def misplaced (y : Plan V k) (u : Anchor V k) : Prop := y (inr u) ≠ u.1

def dropped (y : Plan V k) : ℤ := ∑ a, bit (misplaced y a)

theorem dropped_nn (y : Plan V k) : 0 ≤ dropped y := sum_nonneg fun _ _ => bit_nn _

def Fixed (y : Plan V k) : Prop := ∀ a, y (inr a) = a.1

theorem fixed_of_zero (hz : dropped y = 0) : Fixed y :=
  fun a => not_ne_iff.mp (bit_zero hz a)

def anchorLoss (y : Plan V k) : ℤ :=
  ∑ a : Anchor V k, ∑ t : Index V, bit (y (inr a) ≠ y (inr (a.1,t)))

theorem fixed_loss (fixed : Fixed y) : anchorLoss y = 0 := by
  unfold Fixed at fixed
  simp [anchorLoss, fixed, bit]

theorem loss_row (y : Plan V k) (a : Anchor V k) :
    ∑ t : Index V, bit (y (inr a) ≠ y (inr (a.1,t))) =
      15 * (size V : ℤ) - slice y a.1 (y (inr a)) := by
  simp only [bit_ne, bit_swap (y (inr a)), sum_sub_distrib, slice]
  simp [Index]

/-- Charge each misplaced anchor its outgoing cut incidences within
    the original clique. See `lem:anchor`. -/
theorem anchor_loss (aligned : Aligned y) : 7 * (size V : ℤ) * dropped y ≤ anchorLoss y := by
  unfold anchorLoss dropped
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases e : misplaced y a
  · rw [loss_row, bit_yes e, mul_one]
    have := aligned _ _ (Ne.symm e)
    omega
  · rw [bit_no e, mul_zero]
    exact sum_nonneg fun _ _ => bit_nn _

theorem anchor_only (a : Anchor V k) (t : Index V) :
    bit (a.2 ≠ t) * bit (y (inr a) ≠ y (inr (a.1,t))) =
      bit (y (inr a) ≠ y (inr (a.1,t))) := by
  by_cases ne : a.2 ≠ t
  · rw [bit_yes ne, one_mul]
  · rw [← not_not.mp ne]
    simp [bit]

end StrictExchange
end
