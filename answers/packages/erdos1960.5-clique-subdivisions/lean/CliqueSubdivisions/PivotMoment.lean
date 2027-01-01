module

public import CliqueSubdivisions.PivotMomentGroup

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms Simplicity

variable {m : ℕ} {V : Type} [DecidableEq V]

theorem Moment.bound {v : Slot m → V} {L : ℝ} {K : ℕ}
    (hb : 2 ≤ (branches v).card) (hL : slots m ≤ L*(branches v).card)
    (U : (Slot m → Slot m) → Finset (Slot m))
    (hU : ∀ π : Shuffle m, U (kernel v π) ⊆ branches v)
    (hK : ∀ π : Shuffle m, (U (kernel v π)).card ≤ K) :
    avg (fun π => ((hits v π (U (kernel v π))).card:ℝ)^2) ≤ 8 * (K*L)^2 := by
  have hr : 0 < ((branches v).card:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (∑ j ∈ branches v, ∑ π : Shuffle m, Moment.count v π j ^ 2) ≤
      (branches v).card * (Fintype.card (Shuffle m) * (8*L^2)) := by
    refine (sum_le_sum fun _ hj => Moment.endpoint hj hb hL).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  rw [avg,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  apply le_of_mul_le_mul_left _ hr
  refine (Moment.average_group U hU hK).trans ?_
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring)

/-- The set of endpoints may be chosen after seeing the labelled kernel. -/
theorem hit_square {v : Slot m → V} {L : ℝ} {K : ℕ}
    (hb : 2 ≤ (branches v).card) (hL : slots m ≤ L*(branches v).card)
    (U : (Slot m → Slot m) → Finset (Slot m))
    (hU : ∀ π : Shuffle m, U (kernel v π) ⊆ branches v)
    (hK : ∀ π : Shuffle m, (U (kernel v π)).card ≤ K) :
    avg (fun π => ((hits v π (U (kernel v π))).card:ℝ)^2) ≤ 16 * (K*L)^2 := by
  exact (Moment.bound hb hL U hU hK).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end

end CliqueSubdivisions.Pivot
