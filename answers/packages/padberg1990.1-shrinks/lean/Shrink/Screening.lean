module

public import Shrink.Tests

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Shrink

variable {V : Type} [Fintype V]

/-- A single set of columns certifies failure throughout a contraction phase. See `thm:screen`. -/
theorem screen (I : Type) (S H A : Finset I) (x y : I → ℝ) (c q : ℝ)
    (hd : Disjoint S H) (ha : A ⊆ S ∪ H)
    (hx : ∀ i ∈ H, x i ≤ 1) (hy : ∀ i ∈ H, 0 ≤ y i)
    (ht : star c (S ∪ H) x - q + H.card < ∑ i ∈ A, (x i - y i)) :
    joined c S H x y < q := by
  have he : (∑ i ∈ A, (x i - y i)) ≤
      (∑ i ∈ S, max (x i - y i) 0) + H.card := calc
    _ ≤ ∑ i ∈ A, max (x i - y i) 0 := sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ ∑ i ∈ S ∪ H, max (x i - y i) 0 :=
      sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => le_max_right _ _
    _ ≤ _ := by
      rw [sum_union hd]
      apply add_le_add le_rfl
      have hi := sum_le_card_nsmul H (fun i => max (x i - y i) 0) 1
        fun i h => max_le (by linarith [hx i h, hy i h]) zero_le_one
      simpa using hi
  unfold joined
  rw [shortfall]
  unfold star at *
  rw [sum_union hd] at ht
  linarith [min_le_left (∑ i ∈ H, x i) (∑ i ∈ H, y i)]

end Shrink
