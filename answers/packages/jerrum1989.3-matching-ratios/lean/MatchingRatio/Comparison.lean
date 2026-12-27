module

public import MatchingRatio.Arc

@[expose] public section

open Matrix Finset

namespace MatchingRatio.Linear

variable {I : Type*} [DecidableEq I] [Fintype I]

def Comparison (a : I → ℤ) : Prop := ∃ u v, Arc u ∧ Arc v ∧ a = u + v

/-- Each row in S is a sum of two incidence rows, all other rows are single. -/
theorem compare_det (M : Matrix I I ℤ) (S : Finset I)
    (h : ∀ i ∈ S, Comparison (M i)) (r : ∀ i ∉ S, Arc (M i)) :
    |M.det| ≤ 2 ^ #S := by
  induction S using Finset.induction_on generalizing M with
  | empty => simpa using arc_det M (fun i => r _ (by simp))
  | @insert a S ha ih =>
    obtain ⟨u,v,hu,hv,eq⟩ := h _ (mem_insert_self _ _)
    have bound (w) (hw : Arc w) : |(M.updateRow a w).det| ≤ 2 ^ #S := by
      apply ih
      · intro i hi
        rw [updateRow_ne (show i ≠ a by grind)]
        exact h _ (mem_insert_of_mem hi)
      intro i hi
      by_cases eq' : i = a
      · rwa [eq',updateRow_self]
      rw [updateRow_ne eq']
      exact r _ (by simp [hi,eq'])
    have de : M.det = (M.updateRow a u).det + (M.updateRow a v).det := by
      rw [← det_updateRow_add,← eq,updateRow_eq_self]
    rw [de,card_insert_of_notMem ha,pow_succ,mul_two]
    exact (abs_add_le _ _).trans (add_le_add (bound _ hu) (bound _ hv))

theorem compare_cofactor (M : Matrix I I ℤ) (h : ∀ i, Comparison (M i)) (i j : I) :
    |M.adjugate i j| ≤ 2 ^ (Fintype.card I - 1) := by
  rw [adjugate_apply,← card_univ,← card_erase_of_mem (mem_univ j)]
  apply compare_det
  · intro k hk
    rw [updateRow_ne (mem_erase.mp hk).1]
    exact h k
  intro k hk
  have e : k = j := by simpa using hk
  rw [e,updateRow_self]
  exact unit_arc i

end MatchingRatio.Linear
