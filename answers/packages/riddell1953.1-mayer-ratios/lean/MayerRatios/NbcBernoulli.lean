module

public import MayerRatios.NbcEdges

@[expose] public section

namespace MayerRatios.Nbc

open Finset
open scoped Classical
noncomputable section

variable {α β : Type} [DecidableEq α] {E H A : Finset α} {w : α → ℝ} {e : α}

/-- Probability of retaining precisely the edges in H out of E. -/
def probability (w : α → ℝ) (E H : Finset α) : ℝ :=
  (∏ e ∈ H, w e) * ∏ e ∈ E \ H, (1 - w e)

lemma probability_nonneg (hw : ∀ e, 0 ≤ w e) (hu : ∀ e, w e ≤ 1) (E H : Finset α) :
    0 ≤ probability w E H :=
  mul_nonneg (prod_nonneg fun e _ => hw e) (prod_nonneg fun e _ => sub_nonneg.mpr (hu e))

lemma present_nonzero (h : probability w E H ≠ 0) (he : e ∈ H) : w e ≠ 0 :=
  fun hz => h (by rw [probability,prod_eq_zero he hz,zero_mul])

lemma certain_present (h : probability w E H ≠ 0) (he : e ∈ E) (hw : w e = 1) : e ∈ H := by
  by_contra hn
  have hz : (∏ a ∈ E \ H, (1 - w a)) = 0 :=
    prod_eq_zero (mem_sdiff.mpr ⟨he,hn⟩) (sub_eq_zero.mpr hw.symm)
  exact h (by rw [probability,hz,mul_zero])

/-- The probability that all edges of a prescribed subset are present. -/
lemma marginal (w : α → ℝ) (ha : A ⊆ E) :
    (∏ e ∈ A, w e) = ∑ H ∈ E.powerset, if A ⊆ H then probability w E H else 0 := by
  rw [← sum_filter]
  calc
    _ = (∏ e ∈ A, w e) * ∏ e ∈ E \ A, (w e + (1-w e)) := by simp
    _ = _ := by
      rw [prod_add w (fun e => 1 - w e),mul_sum]
      refine sum_bij' (fun B _ => A ∪ B) (fun H _ => H \ A) ?_ ?_ ?_ ?_ ?_
      · intro B hb
        have hs := mem_powerset.mp hb
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset ha (hs.trans sdiff_subset)),
          subset_union_left⟩
      · intro H hh
        exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hh).1)
          (Subset.refl _))
      · intro B hb
        exact union_sdiff_cancel_left (disjoint_of_subset_right (mem_powerset.mp hb) disjoint_sdiff)
      · intro H hh
        exact union_sdiff_of_subset (mem_filter.mp hh).2
      · intro B hb
        have hd := disjoint_of_subset_right (mem_powerset.mp hb) disjoint_sdiff
        have he : E \ (A ∪ B) = (E \ A) \ B := by
          ext e
          simp only [mem_sdiff,mem_union]
          tauto
        rw [probability,he,prod_union hd,mul_assoc]

/-- Average a finite weighted family of edge sets over independent edge trials. -/
lemma average (w : α → ℝ) (J : Finset β) (edges : β → Finset α) (v : β → ℝ)
    (h : ∀ j ∈ J, edges j ⊆ E) :
    (∑ j ∈ J, v j * ∏ e ∈ edges j, w e) =
      ∑ H ∈ E.powerset, probability w E H * ∑ j ∈ J with edges j ⊆ H, v j := by
  calc
    _ = ∑ j ∈ J, ∑ H ∈ E.powerset, probability w E H *
        (if edges j ⊆ H then v j else 0) := by
      refine sum_congr rfl fun j hj => ?_
      rw [marginal w (h j hj),mul_sum]
      refine sum_congr rfl fun H _ => ?_
      by_cases hs : edges j ⊆ H <;> simp [hs,mul_comm]
    _ = _ := by
      rw [sum_comm]
      simp_rw [sum_filter,mul_sum]

end
end MayerRatios.Nbc
