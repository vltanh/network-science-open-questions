module

public import BeauchampSwitch.Blocks
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public section

open SimpleGraph

namespace BeauchampSwitch
open Blocks

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private def path20Sizes : Fin 13 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]

private def path20Start : Table 13 :=
  ![![2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 6, 6],
    ![1, 2, 1, 2, 3, 4, 5, 6, 7, 8, 4, 5, 5],
    ![2, 1, 2, 1, 2, 3, 4, 5, 6, 7, 3, 4, 4],
    ![3, 2, 1, 2, 1, 2, 3, 4, 5, 6, 2, 3, 3],
    ![4, 3, 2, 1, 2, 1, 2, 3, 4, 5, 1, 2, 2],
    ![5, 4, 3, 2, 1, 2, 1, 2, 3, 4, 2, 3, 3],
    ![6, 5, 4, 3, 2, 1, 2, 1, 2, 3, 3, 4, 4],
    ![7, 6, 5, 4, 3, 2, 1, 2, 1, 2, 4, 5, 5],
    ![8, 7, 6, 5, 4, 3, 2, 1, 2, 1, 5, 6, 6],
    ![9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 6, 7, 7],
    ![5, 4, 3, 2, 1, 2, 3, 4, 5, 6, 2, 1, 1],
    ![6, 5, 4, 3, 2, 3, 4, 5, 6, 7, 1, 2, 2],
    ![6, 5, 4, 3, 2, 3, 4, 5, 6, 7, 1, 2, 2]]

private theorem path20Start_valid : Valid path20Start := by decide +kernel

private def path20StartParent : Fin 13 → Fin 13 :=
  ![1, 2, 3, 4, 4, 4, 5, 6, 7, 8, 4, 10, 10]

private theorem path20Start_tree : (graph path20Sizes path20Start_valid).IsTree :=
  tree path20Start_valid path20StartParent 4 rfl (by decide +kernel) (by decide +kernel)

private def path20End : Table 13 :=
  ![![2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 5, 6],
    ![1, 2, 1, 2, 3, 4, 5, 6, 7, 8, 4, 4, 5],
    ![2, 1, 2, 1, 2, 3, 4, 5, 6, 7, 3, 3, 4],
    ![3, 2, 1, 2, 1, 2, 3, 4, 5, 6, 2, 2, 3],
    ![4, 3, 2, 1, 2, 1, 2, 3, 4, 5, 1, 1, 2],
    ![5, 4, 3, 2, 1, 2, 1, 2, 3, 4, 2, 2, 3],
    ![6, 5, 4, 3, 2, 1, 2, 1, 2, 3, 3, 3, 4],
    ![7, 6, 5, 4, 3, 2, 1, 2, 1, 2, 4, 4, 5],
    ![8, 7, 6, 5, 4, 3, 2, 1, 2, 1, 5, 5, 6],
    ![9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 6, 6, 7],
    ![5, 4, 3, 2, 1, 2, 3, 4, 5, 6, 2, 2, 1],
    ![5, 4, 3, 2, 1, 2, 3, 4, 5, 6, 2, 2, 3],
    ![6, 5, 4, 3, 2, 3, 4, 5, 6, 7, 1, 3, 2]]

private theorem path20End_valid : Valid path20End := by decide +kernel

private def path20EndParent : Fin 13 → Fin 13 :=
  ![1, 2, 3, 4, 4, 4, 5, 6, 7, 8, 4, 4, 10]

private theorem path20End_tree : (graph path20Sizes path20End_valid).IsTree :=
  tree path20End_valid path20EndParent 4 rfl (by decide +kernel) (by decide +kernel)

/-- A tied median in an example of order 20. -/
theorem tied_example :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x w z : V),
      Fintype.card V = 20 ∧ G.IsTree ∧ (move G z w x).IsTree ∧ Leaf G z w ∧
      G.Adj x w ∧ x ≠ z ∧ ¬ G.Adj x z ∧ G.dist x w < G.dist x z ∧
      Median G x ∧ score G w = score G x ∧ beta (move G z w x) < beta G := by
  let G := graph path20Sizes path20Start_valid
  let x := root path20Sizes 4
  let w := root path20Sizes 10
  let z := root path20Sizes 11
  have edit : move G z w x = graph path20Sizes path20End_valid :=
    switch_graph path20Start_valid path20End_valid rfl rfl rfl (by decide) (by decide) (by decide +kernel)
  have leaf : Leaf G z w := by
    refine ⟨rfl, ?_⟩
    intro v adj
    exact (single (n := path20Sizes) (i := 10) rfl v).mpr
      ((by decide : ∀ i, path20Start 11 i = 1 → i = 10) v.1 adj)
  have ne : x ≠ z := fun e ↦ (by decide : (4 : Fin 13) ≠ 11) (congrArg Sigma.fst e)
  have xw : G.Adj x w := rfl
  refine ⟨Vertex path20Sizes, inferInstance, G, x, w, z, ?_, path20Start_tree, ?_, leaf, xw, ne,
    (by decide : path20Start 4 11 ≠ 1), ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · rw [edit]
    exact path20End_tree
  · rw [dist_eq_one_iff_adj.mpr xw, distance path20Start_valid ne]
    exact (by decide : 1 < path20Start 4 11)
  · intro v
    rw [score_eq path20Start_valid, score_eq path20Start_valid]
    have bound : ∀ i : Fin 13,
        weighted path20Sizes (fun j ↦ (path20Start 4 j : ℚ)) - 2 ≤
        weighted path20Sizes (fun j ↦ (path20Start i j : ℚ)) - 2 := by
      intro i
      fin_cases i <;> norm_num [weighted, Fin.sum_univ_succ, path20Sizes, path20Start]
    exact bound _
  · rw [score_eq path20Start_valid, score_eq path20Start_valid]
    norm_num [weighted, Fin.sum_univ_succ, path20Sizes, path20Start, x, w, root]
  · rw [edit]
    unfold beta G
    simp_rw [score_eq path20End_valid, score_eq path20Start_valid]
    rw [sum_blocks path20Sizes (fun i ↦ (weighted path20Sizes (fun j ↦ (path20End i j : ℚ)) - 2)⁻¹),
      sum_blocks path20Sizes (fun i ↦ (weighted path20Sizes (fun j ↦ (path20Start i j : ℚ)) - 2)⁻¹)]
    norm_num [weighted, Fin.sum_univ_succ, path20Sizes, path20End, path20Start]

private def path27Sizes : Fin 17 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10]

private def path27Start : Table 17 :=
  ![![2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 7, 8, 8],
    ![1, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 6, 7, 7],
    ![2, 1, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 5, 6, 6],
    ![3, 2, 1, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 4, 5, 5],
    ![4, 3, 2, 1, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 4, 4],
    ![5, 4, 3, 2, 1, 2, 1, 2, 3, 4, 5, 6, 7, 8, 2, 3, 3],
    ![6, 5, 4, 3, 2, 1, 2, 1, 2, 3, 4, 5, 6, 7, 1, 2, 2],
    ![7, 6, 5, 4, 3, 2, 1, 2, 1, 2, 3, 4, 5, 6, 2, 3, 3],
    ![8, 7, 6, 5, 4, 3, 2, 1, 2, 1, 2, 3, 4, 5, 3, 4, 4],
    ![9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 1, 2, 3, 4, 4, 5, 5],
    ![10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 1, 2, 3, 5, 6, 6],
    ![11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 1, 2, 6, 7, 7],
    ![12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 1, 7, 8, 8],
    ![13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 8, 9, 9],
    ![7, 6, 5, 4, 3, 2, 1, 2, 3, 4, 5, 6, 7, 8, 2, 1, 1],
    ![8, 7, 6, 5, 4, 3, 2, 3, 4, 5, 6, 7, 8, 9, 1, 2, 2],
    ![8, 7, 6, 5, 4, 3, 2, 3, 4, 5, 6, 7, 8, 9, 1, 2, 2]]

private theorem path27Start_valid : Valid path27Start := by decide +kernel

private def path27StartParent : Fin 17 → Fin 17 :=
  ![1, 2, 3, 4, 5, 6, 6, 6, 7, 8, 9, 10, 11, 12, 6, 14, 14]

private theorem path27Start_tree : (graph path27Sizes path27Start_valid).IsTree :=
  tree path27Start_valid path27StartParent 6 rfl (by decide +kernel) (by decide +kernel)

private def path27End : Table 17 :=
  ![![2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 7, 7, 8],
    ![1, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 6, 6, 7],
    ![2, 1, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 5, 5, 6],
    ![3, 2, 1, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 4, 4, 5],
    ![4, 3, 2, 1, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 3, 4],
    ![5, 4, 3, 2, 1, 2, 1, 2, 3, 4, 5, 6, 7, 8, 2, 2, 3],
    ![6, 5, 4, 3, 2, 1, 2, 1, 2, 3, 4, 5, 6, 7, 1, 1, 2],
    ![7, 6, 5, 4, 3, 2, 1, 2, 1, 2, 3, 4, 5, 6, 2, 2, 3],
    ![8, 7, 6, 5, 4, 3, 2, 1, 2, 1, 2, 3, 4, 5, 3, 3, 4],
    ![9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 1, 2, 3, 4, 4, 4, 5],
    ![10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 1, 2, 3, 5, 5, 6],
    ![11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 1, 2, 6, 6, 7],
    ![12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 1, 7, 7, 8],
    ![13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 8, 8, 9],
    ![7, 6, 5, 4, 3, 2, 1, 2, 3, 4, 5, 6, 7, 8, 2, 2, 1],
    ![7, 6, 5, 4, 3, 2, 1, 2, 3, 4, 5, 6, 7, 8, 2, 2, 3],
    ![8, 7, 6, 5, 4, 3, 2, 3, 4, 5, 6, 7, 8, 9, 1, 3, 2]]

private theorem path27End_valid : Valid path27End := by decide +kernel

private def path27EndParent : Fin 17 → Fin 17 :=
  ![1, 2, 3, 4, 5, 6, 6, 6, 7, 8, 9, 10, 11, 12, 6, 6, 14]

private theorem path27End_tree : (graph path27Sizes path27End_valid).IsTree :=
  tree path27End_valid path27EndParent 6 rfl (by decide +kernel) (by decide +kernel)

/-- A unique median in an example of order 27. -/
theorem unique_example :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x w z : V),
      Fintype.card V = 27 ∧ G.IsTree ∧ (move G z w x).IsTree ∧ Leaf G z w ∧
      G.Adj x w ∧ x ≠ z ∧ ¬ G.Adj x z ∧ G.dist x w < G.dist x z ∧
      (∀ v, v ≠ x → score G x < score G v) ∧ beta (move G z w x) < beta G := by
  let G := graph path27Sizes path27Start_valid
  let x := root path27Sizes 6
  let w := root path27Sizes 14
  let z := root path27Sizes 15
  have edit : move G z w x = graph path27Sizes path27End_valid :=
    switch_graph path27Start_valid path27End_valid rfl rfl rfl (by decide) (by decide) (by decide +kernel)
  have leaf : Leaf G z w := by
    refine ⟨rfl, ?_⟩
    intro v adj
    exact (single (n := path27Sizes) (i := 14) rfl v).mpr
      ((by decide : ∀ i, path27Start 15 i = 1 → i = 14) v.1 adj)
  have ne : x ≠ z := fun e ↦ (by decide : (6 : Fin 17) ≠ 15) (congrArg Sigma.fst e)
  have xw : G.Adj x w := rfl
  refine ⟨Vertex path27Sizes, inferInstance, G, x, w, z, ?_, path27Start_tree, ?_, leaf, xw, ne,
    (by decide : path27Start 6 15 ≠ 1), ?_, ?_, ?_⟩
  · decide +kernel
  · rw [edit]
    exact path27End_tree
  · rw [dist_eq_one_iff_adj.mpr xw, distance path27Start_valid ne]
    exact (by decide : 1 < path27Start 6 15)
  · intro v vn
    rw [score_eq path27Start_valid, score_eq path27Start_valid]
    have ne : v.1 ≠ 6 := mt (single (n := path27Sizes) (i := 6) rfl v).mpr vn
    have bound : ∀ i : Fin 17, i ≠ 6 →
        weighted path27Sizes (fun j ↦ (path27Start 6 j : ℚ)) - 2 <
        weighted path27Sizes (fun j ↦ (path27Start i j : ℚ)) - 2 := by
      intro i h
      fin_cases i
      all_goals first | exact (h rfl).elim | norm_num [weighted, Fin.sum_univ_succ, path27Sizes, path27Start]
    exact bound _ ne
  · rw [edit]
    unfold beta G
    simp_rw [score_eq path27End_valid, score_eq path27Start_valid]
    rw [sum_blocks path27Sizes (fun i ↦ (weighted path27Sizes (fun j ↦ (path27End i j : ℚ)) - 2)⁻¹),
      sum_blocks path27Sizes (fun i ↦ (weighted path27Sizes (fun j ↦ (path27Start i j : ℚ)) - 2)⁻¹)]
    norm_num [weighted, Fin.sum_univ_succ, path27Sizes, path27End, path27Start]

end BeauchampSwitch
