module

public import CliqueSubdivisions.BareAdjacentPoisson

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Histogram

variable {n d a : ℕ} {z p ε : ℝ}

variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {X : Ω → ℕ}

private lemma adjacent_project (hw : ∑ s, w s = 1) (E : ℕ → Prop) (a : ℕ) :
    prob w (fun s => E (if a+1 ≤ X s then a+1 else a)) =
      (if E a then 1-prob w (fun s => a+1 ≤ X s) else 0) +
      (if E (a+1) then prob w (fun s => a+1 ≤ X s) else 0) := by
  rw [← prob_not hw]
  unfold prob
  rw [ite_sum_zero,ite_sum_zero,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases h : a+1 ≤ X s <;> simp [h]

/-- Test the projection onto the two adjacent values against any event. -/
lemma adjacent_event (hw : ∀ s, 0 ≤ w s) (hw₁ : ∑ s, w s = 1)
    (X : Ω → ℕ) (a : ℕ) (p : ℝ) (E : ℕ → Prop) :
    |prob w (fun s => E (X s)) -
        ((if E a then 1-p else 0) + (if E (a+1) then p else 0))| ≤
      (1-prob w (fun s => a ≤ X s) + prob w (fun s => a+2 ≤ X s)) +
        |prob w (fun s => a+1 ≤ X s)-p| := by
  let Y s := if a+1 ≤ X s then a+1 else a
  let B s := ¬ a ≤ X s ∨ a+2 ≤ X s
  have hB : prob w B ≤ 1-prob w (fun s => a ≤ X s) + prob w (fun s => a+2 ≤ X s) := by
    rw [← prob_not hw₁]
    exact prob_add hw fun _ h h' => h.resolve_left h'
  have he (s) (hs : ¬ B s) : Y s = X s := by
    unfold Y
    unfold B at hs
    split <;> omega
  refine (abs_sub_le _ (prob w (fun s => E (Y s))) _).trans (add_le_add ?_ ?_)
  · refine le_trans ?_ hB
    rw [abs_sub_le_iff]
    constructor
    · refine sub_le_iff_le_add'.mpr (prob_add hw ?_)
      intro s h₁ h₂
      by_contra hs
      exact h₂ (by rwa [he s hs])
    · refine sub_le_iff_le_add'.mpr (prob_add hw ?_)
      intro s h₁ h₂
      by_contra hs
      exact h₂ (by rwa [← he s hs])
  unfold Y
  rw [adjacent_project hw₁]
  by_cases ha : E a <;> by_cases hb : E (a+1) <;>
    simp only [ha,hb,ite_true,ite_false,add_zero,zero_add,
      sub_add_cancel,sub_self,abs_zero,sub_sub_sub_cancel_left,abs_sub_comm] <;>
    first | exact abs_nonneg _ | exact le_refl _

end

end CliqueSubdivisions.Bare
