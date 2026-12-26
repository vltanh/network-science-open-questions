module

public import BeauchampSwitch.Blocks
public import BeauchampSwitch.Index
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open SimpleGraph

namespace BeauchampSwitch
open Blocks

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

private def copies (m : ℕ) : Fin 12 → ℕ :=
  ![0,0,0,4*m+17,0,0,0,0,m+3,m+3,m+3,m+3]

private def before : Table 12 :=
  ![![2, 1, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2],
    ![1, 2, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3],
    ![2, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
    ![2, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
    ![1, 2, 3, 3, 2, 2, 2, 2, 1, 3, 3, 3],
    ![1, 2, 3, 3, 2, 2, 2, 2, 3, 1, 3, 3],
    ![1, 2, 3, 3, 2, 2, 2, 2, 3, 3, 1, 3],
    ![1, 2, 3, 3, 2, 2, 2, 2, 3, 3, 3, 1],
    ![2, 3, 4, 4, 1, 3, 3, 3, 2, 4, 4, 4],
    ![2, 3, 4, 4, 3, 1, 3, 3, 4, 2, 4, 4],
    ![2, 3, 4, 4, 3, 3, 1, 3, 4, 4, 2, 4],
    ![2, 3, 4, 4, 3, 3, 3, 1, 4, 4, 4, 2]]

private theorem before_valid : Valid before := by decide +kernel

private def afterMove : Table 12 :=
  ![![2, 1, 1, 2, 1, 1, 1, 1, 2, 2, 2, 2],
    ![1, 2, 2, 1, 2, 2, 2, 2, 3, 3, 3, 3],
    ![1, 2, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3],
    ![2, 1, 3, 2, 3, 3, 3, 3, 4, 4, 4, 4],
    ![1, 2, 2, 3, 2, 2, 2, 2, 1, 3, 3, 3],
    ![1, 2, 2, 3, 2, 2, 2, 2, 3, 1, 3, 3],
    ![1, 2, 2, 3, 2, 2, 2, 2, 3, 3, 1, 3],
    ![1, 2, 2, 3, 2, 2, 2, 2, 3, 3, 3, 1],
    ![2, 3, 3, 4, 1, 3, 3, 3, 2, 4, 4, 4],
    ![2, 3, 3, 4, 3, 1, 3, 3, 4, 2, 4, 4],
    ![2, 3, 3, 4, 3, 3, 1, 3, 4, 4, 2, 4],
    ![2, 3, 3, 4, 3, 3, 3, 1, 4, 4, 4, 2]]

private theorem afterMove_valid : Valid afterMove := by decide +kernel

private def beforeParent : Fin 12 → Fin 12 :=
  ![0,0,1,1,0,0,0,0,4,5,6,7]

private theorem before_tree (m : ℕ) : (graph (copies m) before_valid).IsTree :=
  tree before_valid beforeParent 0 rfl (by intro i; fin_cases i <;> rfl) (by decide +kernel)

private def beforeRow (r : ℚ) : Fin 12 → ℚ :=
  ![16*r+75,16*r+76,24*r+115,24*r+115,22*r+106,22*r+106,
    22*r+106,22*r+106,30*r+145,30*r+145,30*r+145,30*r+145]

private theorem before_scores (m : ℕ) (u : Vertex (copies m)) :
    score (graph (copies m) before_valid) u = beforeRow m u.1 := by
  rw [score_eq]
  generalize u.1 = i
  fin_cases i <;> norm_num [weighted, Fin.sum_univ_succ, copies, before, beforeRow] <;> ring

private theorem before_median (m : ℕ) (u : Vertex (copies m)) (hne : u ≠ root (copies m) 0) :
    score (graph (copies m) before_valid) (root (copies m) 0) <
    score (graph (copies m) before_valid) u := by
  have ne : u.1 ≠ 0 := mt (single (n := copies m) rfl u).mpr hne
  rw [before_scores, before_scores]
  generalize u.1 = i at ne ⊢
  fin_cases i
  · exact (ne rfl).elim
  all_goals norm_num [root, beforeRow]
  all_goals linarith [(Nat.cast_nonneg (α := ℚ) m)]

private def afterMoveParent : Fin 12 → Fin 12 :=
  ![0,0,0,1,0,0,0,0,4,5,6,7]

private theorem afterMove_tree (m : ℕ) : (graph (copies m) afterMove_valid).IsTree :=
  tree afterMove_valid afterMoveParent 0 rfl (by intro i; fin_cases i <;> rfl) (by decide +kernel)

private def afterMoveRow (r : ℚ) : Fin 12 → ℚ :=
  ![16*r+74,16*r+77,24*r+113,24*r+116,22*r+105,22*r+105,
    22*r+105,22*r+105,30*r+144,30*r+144,30*r+144,30*r+144]

private theorem afterMove_scores (m : ℕ) (u : Vertex (copies m)) :
    score (graph (copies m) afterMove_valid) u = afterMoveRow m u.1 := by
  rw [score_eq]
  generalize u.1 = i
  fin_cases i <;> norm_num [weighted, Fin.sum_univ_succ, copies, afterMove, afterMoveRow] <;> ring

private theorem afterMove_median (m : ℕ) (u : Vertex (copies m)) (hne : u ≠ root (copies m) 0) :
    score (graph (copies m) afterMove_valid) (root (copies m) 0) <
    score (graph (copies m) afterMove_valid) u := by
  have ne : u.1 ≠ 0 := mt (single (n := copies m) rfl u).mpr hne
  rw [afterMove_scores, afterMove_scores]
  generalize u.1 = i at ne ⊢
  fin_cases i
  · exact (ne rfl).elim
  all_goals norm_num [root, afterMoveRow]
  all_goals linarith [(Nat.cast_nonneg (α := ℚ) m)]

private theorem before_index (m : ℕ) :
    beta (graph (copies m) before_valid) = beforeIndex m := by
  unfold beta
  simp_rw [before_scores]
  rw [sum_blocks (copies m) (fun i ↦ (beforeRow m i)⁻¹)]
  norm_num [weighted, Fin.sum_univ_succ, copies, beforeRow, beforeIndex]
  ring

private theorem after_index (m : ℕ) :
    beta (graph (copies m) afterMove_valid) = afterIndex m := by
  unfold beta
  simp_rw [afterMove_scores]
  rw [sum_blocks (copies m) (fun i ↦ (afterMoveRow m i)⁻¹)]
  norm_num [weighted, Fin.sum_univ_succ, copies, afterMoveRow, afterIndex]
  ring

private theorem diam {d : Table 12} (h : Valid d) (n : Fin 12 → ℕ)
    (bound : ∀ i j, d i j ≤ 4) (hit : d 8 9 = 4) :
    (∀ u v, (graph n h).dist u v ≤ 4) ∧ (∃ u v, (graph n h).dist u v = 4) := by
  constructor
  · intro u v
    by_cases eq : u = v
    · subst v
      simp
    rw [distance h eq]
    exact bound _ _
  · have ne : root n 8 ≠ root n 9 := fun e ↦ (by decide : (8 : Fin 12) ≠ 9) (congrArg Sigma.fst e)
    exact ⟨_, _, (distance h ne).trans hit⟩

/-- A leaf switch to the unique median can decrease the index at diameter four. -/
theorem reversal (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x w z : V),
      Fintype.card V = 8 * m + 41 ∧ G.IsTree ∧ (move G z w x).IsTree ∧
      (∀ u v, G.dist u v ≤ 4) ∧ (∃ u v, G.dist u v = 4) ∧
      (∀ u v, (move G z w x).dist u v ≤ 4) ∧ (∃ u v, (move G z w x).dist u v = 4) ∧
      Leaf G z w ∧ G.Adj x w ∧ x ≠ z ∧ ¬ G.Adj x z ∧ G.dist x w < G.dist x z ∧
      (∀ v, v ≠ x → score G x < score G v) ∧
      (∀ v, v ≠ x → score (move G z w x) x < score (move G z w x) v) ∧
      beta (move G z w x) < beta G := by
  let n := copies m
  let G := graph n before_valid
  let x := root n 0
  let w := root n 1
  let z := root n 2
  have h₀ : n 0 = 0 := rfl
  have h₁ : n 1 = 0 := rfl
  have h₂ : n 2 = 0 := rfl
  have changeGraph : move G z w x = graph n afterMove_valid :=
    switch_graph before_valid afterMove_valid h₀ h₂ h₁ (by decide) (by decide) (by decide +kernel)
  have xz : x ≠ z := fun e ↦ (by decide : (0 : Fin 12) ≠ 2) (congrArg Sigma.fst e)
  have leaf : Leaf G z w := by
    refine ⟨rfl, ?_⟩
    intro v zv
    exact (single h₁ v).mpr ((by decide : ∀ i, before 2 i = 1 → i = 1) v.1 zv)
  have xw : G.Adj x w := rfl
  have low : G.dist x w < G.dist x z := by
    rw [dist_eq_one_iff_adj.mpr xw, distance before_valid xz]
    exact (by decide : 1 < before 0 2)
  obtain ⟨d, hit⟩ := diam before_valid n (by decide +kernel) rfl
  obtain ⟨d', hit'⟩ := diam afterMove_valid n (by decide +kernel) rfl
  refine ⟨Vertex n, inferInstance, G, x, w, z, ?_, before_tree m, ?_, d, hit, ?_, ?_, leaf,
    xw, xz, (by decide : before 0 2 ≠ 1), low, before_median m, ?_, ?_⟩
  · simp [n, Vertex, Fintype.card_sigma, Fin.sum_univ_succ, copies]
    omega
  · rw [changeGraph]
    exact afterMove_tree m
  · rw [changeGraph]
    exact d'
  · rw [changeGraph]
    exact hit'
  · rw [changeGraph]
    exact afterMove_median m
  · rw [changeGraph]
    unfold G n
    rw [before_index, after_index]
    exact index_lt _ (Nat.cast_nonneg _)

end BeauchampSwitch
