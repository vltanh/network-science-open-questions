module

public import MedianStability.Extremal
public import MedianStability.Blocks
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public section

open SimpleGraph

namespace MedianStability
open Blocks

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private def before : Table 8 :=
  ![![2, 2, 1, 1, 1, 1, 2, 2],
    ![2, 2, 1, 1, 1, 3, 1, 1],
    ![1, 1, 2, 2, 2, 2, 1, 2],
    ![1, 1, 2, 2, 2, 2, 2, 1],
    ![1, 1, 2, 2, 2, 2, 2, 2],
    ![1, 3, 2, 2, 2, 2, 3, 3],
    ![2, 1, 1, 2, 2, 3, 2, 2],
    ![2, 1, 2, 1, 2, 3, 2, 2]]

private theorem before_valid : Valid before := by decide +kernel

private def inserted : Table 8 :=
  ![![2, 1, 1, 1, 1, 1, 2, 2],
    ![1, 2, 1, 1, 1, 2, 1, 1],
    ![1, 1, 2, 2, 2, 2, 1, 2],
    ![1, 1, 2, 2, 2, 2, 2, 1],
    ![1, 1, 2, 2, 2, 2, 2, 2],
    ![1, 2, 2, 2, 2, 2, 3, 3],
    ![2, 1, 1, 2, 2, 3, 2, 2],
    ![2, 1, 2, 1, 2, 3, 2, 2]]

private theorem inserted_valid : Valid inserted := by decide +kernel

private def moved : Table 8 :=
  ![![2, 1, 1, 1, 1, 1, 2, 2],
    ![1, 2, 2, 1, 1, 2, 1, 1],
    ![1, 2, 2, 2, 2, 2, 1, 3],
    ![1, 1, 2, 2, 2, 2, 2, 1],
    ![1, 1, 2, 2, 2, 2, 2, 2],
    ![1, 2, 2, 2, 2, 2, 3, 3],
    ![2, 1, 1, 2, 2, 3, 2, 2],
    ![2, 1, 3, 1, 2, 3, 2, 2]]

private theorem moved_valid : Valid moved := by decide +kernel

private def election : Table 10 :=
  ![![2, 3, 2, 2, 1, 1, 1, 2, 3, 1],
    ![3, 2, 1, 1, 2, 2, 3, 2, 1, 4],
    ![2, 1, 2, 2, 1, 3, 3, 3, 2, 3],
    ![2, 1, 2, 2, 3, 1, 3, 3, 2, 3],
    ![1, 2, 1, 3, 2, 2, 2, 3, 3, 2],
    ![1, 2, 3, 1, 2, 2, 2, 3, 3, 2],
    ![1, 3, 3, 3, 2, 2, 2, 1, 2, 2],
    ![2, 2, 3, 3, 3, 3, 1, 2, 1, 3],
    ![3, 1, 2, 2, 3, 3, 2, 1, 2, 4],
    ![1, 4, 3, 3, 2, 2, 2, 3, 4, 2]]

private theorem election_valid : Valid election := by decide +kernel

private def shortcut : Table 10 :=
  ![![2, 2, 1, 2, 1, 1, 1, 2, 3, 1],
    ![2, 2, 1, 1, 2, 2, 3, 2, 1, 3],
    ![1, 1, 2, 2, 1, 2, 2, 3, 2, 2],
    ![2, 1, 2, 2, 3, 1, 3, 3, 2, 3],
    ![1, 2, 1, 3, 2, 2, 2, 3, 3, 2],
    ![1, 2, 2, 1, 2, 2, 2, 3, 3, 2],
    ![1, 3, 2, 3, 2, 2, 2, 1, 2, 2],
    ![2, 2, 3, 3, 3, 3, 1, 2, 1, 3],
    ![3, 1, 2, 2, 3, 3, 2, 1, 2, 4],
    ![1, 3, 2, 3, 2, 2, 2, 3, 4, 2]]

private theorem shortcut_valid : Valid shortcut := by decide +kernel

private def copies (m : ℕ) : Fin 8 → ℕ :=
  ![0,0,0,0,0,m+1,m+1,m]

private def voters : Fin 10 → ℕ :=
  ![0,0,0,0,2,2,0,1,6,2]

private theorem scores (m : ℕ) (i : Fin 8) :
    weighted (copies m) (fun j ↦ (before i j : ℤ)) - 2 =
    (![5*m+13,5*m+14,5*m+14,5*m+15,6*m+16,8*m+21,7*m+18,7*m+18] : Fin 8 → ℕ) i := by
  fin_cases i <;> norm_num [weighted, Fin.sum_univ_succ, copies, before] <;> omega

/-- Joint equality in the insertion and switch bounds. -/
theorem switch_loss (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x z w : V),
      Fintype.card V = 3 * m + 10 ∧ G.Connected ∧ x ≠ z ∧ G.Adj x w ∧ G.Adj z w ∧
      ¬ G.Adj x z ∧ G.dist x w < G.dist x z ∧
      (∀ v, G.dist x v ≤ 2) ∧ (∀ v, v ≠ x → total G x < total G v) ∧
      (switch G x z w).Connected ∧ total (switch G x z w) x < total G x ∧
      total (switch G x z w) z + m = total (switch G x z w) x ∧
      total (G ⊔ edge x z) z + m + 1 = total (G ⊔ edge x z) x := by
  let n := copies m
  let G := graph n before_valid
  have h₀ : n 0 = 0 := rfl
  have h₁ : n 1 = 0 := rfl
  have h₂ : n 2 = 0 := rfl
  have add : G ⊔ edge (root n 0) (root n 1) = graph n inserted_valid :=
    add_graph before_valid inserted_valid h₀ h₁ (by decide) (by decide +kernel)
  have move : switch G (root n 0) (root n 1) (root n 2) = graph n moved_valid :=
    switch_graph before_valid moved_valid h₀ h₁ h₂ (by decide) (by decide) (by decide +kernel)
  have ne : root n 0 ≠ root n 1 := fun e ↦ (by decide : (0 : Fin 8) ≠ 1) (congrArg Sigma.fst e)
  have nw : root n 0 ≠ root n 2 := fun e ↦ (by decide : (0 : Fin 8) ≠ 2) (congrArg Sigma.fst e)
  refine ⟨Vertex n, inferInstance, G, root n 0, root n 1, root n 2,
    ?_, connected before_valid n 0, ne, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Vertex, Fintype.card_sigma, n, copies, Fin.sum_univ_succ]
    omega
  · exact (by decide : before 0 1 ≠ 1)
  · rw [show G = graph n before_valid from rfl, distance before_valid nw, distance before_valid ne]
    exact (by decide : before 0 2 < before 0 1)
  · intro v
    by_cases e : root n 0 = v
    · subst v
      simp
    rw [show G = graph n before_valid from rfl, distance before_valid e]
    exact (by decide : ∀ i, before 0 i ≤ 2) v.1
  · intro v hv
    have h : v.1 ≠ 0 := mt (single h₀ v).mpr hv
    unfold G n
    rw [total_eq, total_eq, scores, scores]
    generalize v.1 = i at h ⊢
    fin_cases i
    · exact (h rfl).elim
    all_goals norm_num [root]
    all_goals omega
  · rw [move]
    exact connected moved_valid n 0
  · rw [move]
    unfold G n
    rw [total_eq, total_eq]
    norm_num [weighted, Fin.sum_univ_succ, copies, moved, before, root]
  · rw [move, total_eq, total_eq]
    norm_num [weighted, Fin.sum_univ_succ, n, copies, moved, root]
    omega
  · rw [add, total_eq, total_eq]
    norm_num [weighted, Fin.sum_univ_succ, n, copies, inserted, root]
    omega

/-- At eccentricity three even a strict majority against every rival can fail. -/
theorem majority_loss :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x z y : V),
      G.Connected ∧ x ≠ z ∧ ¬ G.Adj x z ∧ y ≠ z ∧ G.dist x y = 3 ∧
      (∀ v, G.dist x v ≤ 3) ∧ (∀ v, v ≠ x → total G x < total G v) ∧
      (∀ v, v ≠ x → 0 < margin G x v 1) ∧ Unbeaten G x ∧
      total (G ⊔ edge x z) y < total (G ⊔ edge x z) x := by
  let G := graph voters election_valid
  have h₀ : voters 0 = 0 := rfl
  have h₂ : voters 2 = 0 := rfl
  have add : G ⊔ edge (root voters 0) (root voters 2) = graph voters shortcut_valid :=
    add_graph election_valid shortcut_valid h₀ h₂ (by decide) (by decide +kernel)
  have ne {i j : Fin 10} (ij : i ≠ j) : root voters i ≠ root voters j :=
    fun e ↦ ij (congrArg Sigma.fst e)
  have strict (v : Vertex voters) (hv : v ≠ root voters 0) :
      0 < margin G (root voters 0) v 1 := by
    rw [margin_eq election_valid _ _ hv.symm]
    have small : ∀ i : Fin 10, i ≠ 0 → 0 < weighted voters (vote election 0 i) := by
      simp only [weighted, Fin.sum_univ_succ]
      decide +kernel
    exact small v.1 (mt (single h₀ v).mpr hv)
  refine ⟨Vertex voters, inferInstance, G, root voters 0, root voters 2, root voters 1,
    connected election_valid voters 0, ne (by decide), ?_, ne (by decide), ?_, ?_, ?_,
    strict, ?_, ?_⟩
  · exact (by decide : election 0 2 ≠ 1)
  · exact (distance election_valid (ne (i := 0) (j := 1) (by decide))).trans rfl
  · intro v
    by_cases e : root voters 0 = v
    · subst v
      simp
    rw [distance election_valid e]
    exact (by decide : ∀ i, election 0 i ≤ 3) v.1
  · intro v hv
    rw [total_eq election_valid, total_eq election_valid]
    have small : ∀ i : Fin 10, i ≠ 0 →
        weighted voters (fun j ↦ (election 0 j : ℤ)) - 2 <
        weighted voters (fun j ↦ (election i j : ℤ)) - 2 := by
      simp only [weighted, Fin.sum_univ_succ]
      decide +kernel
    exact small v.1 (mt (single h₀ v).mpr hv)
  · rw [unbeaten_iff]
    intro v
    by_cases e : v = root voters 0
    · subst v
      have := margin_neg G (root voters 0) (root voters 0) 1
      omega
    exact (strict v e).le
  · rw [add, total_eq, total_eq]
    simp only [weighted, Fin.sum_univ_succ]
    decide +kernel


end MedianStability
