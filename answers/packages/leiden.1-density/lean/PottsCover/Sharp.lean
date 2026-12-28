module

public import PottsCover.Comparison

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PottsCover

variable {V : Type}

lemma path_partition : IsPartition pathParts := by
  constructor
  · intro v
    fin_cases v <;> simp [ExistsUnique, pathParts]
  · simp [pathParts]

lemma centers {S : Finset (Fin 4)} (h : S ⊆ {1,2}) :
    S = ∅ ∨ S = {1} ∨ S = {2} ∨ S = {1,2} := by
  have he : ({1,2} : Finset (Fin 4)).powerset = {∅,{1},{2},{1,2}} := by decide
  have hS := mem_powerset.mpr h
  simpa only [he, mem_insert, mem_singleton] using hS

lemma path_stable (g : ℝ) (hg : 1/2 ≤ g) (hlt : g < 1) :
    SubsetOptimal path g pathParts := by
  intro C hc D hd hne S hs
  simp only [pathParts, mem_insert, mem_singleton] at hc hd
  rw [offer_split path g hs]
  rcases hc with rfl | rfl | rfl
  · rcases hd with rfl | rfl | rfl | rfl
    all_goals try exact (hne rfl).elim
    all_goals rcases centers hs with rfl | rfl | rfl | rfl
    all_goals
      simp only [offer, arcs, deg, score, slack, sum_empty, sum_singleton, sum_insert,
        mem_singleton, show (1 : Fin 4) ≠ 2 by decide, not_false_eq_true]
      norm_num [edge, path]
    all_goals linarith
  · rcases hd with rfl | rfl | rfl | rfl
    all_goals try exact (hne rfl).elim
    all_goals rcases subset_singleton_iff.mp hs with rfl | rfl
    all_goals
      simp only [offer, arcs, deg, score, slack, sum_empty, sum_singleton, sum_insert,
        mem_singleton, show (1 : Fin 4) ≠ 2 by decide, not_false_eq_true]
      norm_num [edge, path]
    all_goals linarith
  · rcases hd with rfl | rfl | rfl | rfl
    all_goals try exact (hne rfl).elim
    all_goals rcases subset_singleton_iff.mp hs with rfl | rfl
    all_goals
      simp only [offer, arcs, deg, score, slack, sum_empty, sum_singleton, sum_insert,
        mem_singleton, show (1 : Fin 4) ≠ 2 by decide, not_false_eq_true]
      norm_num [edge, path]
    all_goals linarith

/-- A middle edge and separate endpoints of a path attain equality. See `thm:sharp`. -/
theorem sharp (g : ℝ) (hg : 1/2 ≤ g) (hlt : g < 1) :
    IsPartition pathParts ∧ SubsetOptimal path g pathParts ∧
    quality path g pathParts = 1-g ∧ ∀ x, Covers path x → 2 ≤ ∑ v, x v := by
  refine ⟨path_partition, path_stable g hg hlt, ?_, ?_⟩
  · have h : ({1,2} : Finset (Fin 4)) ∉ ({{0},{3}} : Finset (Finset (Fin 4))) := by decide
    rw [quality, pathParts, sum_insert h, sum_pair (by decide : ({0} : Finset (Fin 4)) ≠ {3}),
      score_single, score_single]
    simp only [score, arcs, deg, sum_pair (by decide : (1 : Fin 4) ≠ 2)]
    norm_num [path, edge]
  · intro x hx
    have h₁ := hx.2 0 1 (by simp [path])
    have h₂ := hx.2 2 3 (by simp [path])
    have h : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
    rw [h]
    norm_num [sum_insert]
    linarith

end PottsCover
