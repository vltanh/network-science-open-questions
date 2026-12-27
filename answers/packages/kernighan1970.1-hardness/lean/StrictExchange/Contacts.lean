module

public import StrictExchange.AnchorLoss

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

/-- Saving on the mover incidences, counting each edge once. -/
def saving (y : Plan V k) : ℤ :=
  ∑ u, ∑ a, bit (R.incidence u a) * (bit (y (inl u) = y (inr a)) - bit (u.1 = a.1))

/-- Saving for one mover if the anchors remain in place. -/
def credit (y : Plan V k) (u : Player V k) : ℤ :=
  ∑ a, bit (R.incidence u a) * (bit (y (inl u) = a.1) - bit (u.1 = a.1))

theorem saving_fixed (fixed : Fixed y) :
    R.saving y = ∑ u, R.credit y u := by
  unfold Fixed at fixed
  simp only [saving, credit, fixed]

theorem incident_source (u : Player V k) (a : Anchor V k) :
    bit (R.incidence u a) ≤ bit (u.1 = a.1) + bit (u.1 = (advance k).symm a.1) := by
  by_cases ha : R.incidence u a
  · rw [bit_yes ha]
    rcases ha with ⟨e,_⟩|⟨e,_⟩
    · rw [bit_yes e.symm]
      exact le_add_of_nonneg_right (bit_nn _)
    · rw [bit_yes (show u.1 = (advance k).symm a.1 by simp [e])]
      exact le_add_of_nonneg_left (bit_nn _)
  · rw [bit_no ha]
    exact add_nonneg (bit_nn _) (bit_nn _)

theorem incident_count (a : Anchor V k) : ∑ u, bit (R.incidence u a) ≤ 2 * (size V : ℤ) := by
  refine (sum_le_sum fun u (_ : u ∈ univ) => R.incident_source u a).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp [size, ← mul_sum, sum_add_distrib, two_mul]
  ring

/-- Moving anchors can alter only the incidences with their own
    movers and those from the preceding block. See `lem:contacts`. -/
theorem contacts (y : Plan V k) :
    R.saving y ≤ (∑ u, R.credit y u) + 2 * (size V : ℤ) * dropped y := by
  have localBound (a : Anchor V k) :
      (∑ u, bit (R.incidence u a) * (bit (y (inl u) = y (inr a)) - bit (y (inl u) = a.1))) ≤
        2 * (size V : ℤ) * bit (misplaced y a) := by
    refine le_trans (b := (∑ u, bit (R.incidence u a)) * bit (misplaced y a)) ?_
      (mul_le_mul_of_nonneg_right (R.incident_count a) (bit_nn _))
    rw [sum_mul]
    refine sum_le_sum fun u _ => bit_times _ ?_
    unfold misplaced
    have := bit_tri (y (inl u)) a.1 (y (inr a))
    rw [bit_sym a.1] at this
    omega
  have tot := sum_le_sum (fun a (_ : a ∈ univ) => localBound a)
  rw [sum_comm, ← mul_sum] at tot
  unfold saving credit dropped
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) tot
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by ring

end Design

end StrictExchange
end
