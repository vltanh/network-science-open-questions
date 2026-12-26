module

public import CliqueScores.Precision
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public section

open Matrix

namespace CliqueScores

namespace Blocks

private noncomputable def A : Matrix (Fin 7) (Fin 7) ℝ :=
  !![0, 1, 1, 1, 1, 1, 1;
     1, 0, 1, 0, 1, 0, 0;
     1, 1, 0, 1, 0, 0, 0;
     1, 0, 1, 0, 0, 1, 1;
     1, 1, 0, 0, 0, 1, 1;
     1, 0, 0, 1, 1, 0, 0;
     1, 0, 0, 1, 1, 0, 0]

private noncomputable def B : Matrix (Fin 7) (Fin 7) ℝ :=
  !![0, 1, 1, 1, 1, 1, 1;
     1, 0, 0, 1, 0, 1, 0;
     1, 0, 0, 0, 1, 0, 1;
     1, 1, 0, 0, 1, 0, 1;
     1, 0, 1, 1, 0, 1, 0;
     1, 1, 0, 0, 1, 0, 0;
     1, 0, 1, 1, 0, 0, 0]

private def C : Finset (Fin 7) := {0, 1, 2}

private lemma binary : Mutual A ∧ Mutual B := by
  constructor <;> unfold Mutual <;> refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> first | left; rfl | right; rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> first | left; rfl | right; rfl

private lemma disagree : Clique A C ∧ ¬ Complete B C := by
  constructor
  · refine ⟨by decide, ?_, ?_⟩
    · intro i hi j hj hij
      simp [C] at hi hj
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first | rfl | contradiction
    · intro D hd hc
      refine Finset.Subset.antisymm ?_ hd
      intro i hi
      by_cases h : i = 1 ∨ i = 2
      · simp [C, h]
      have e := hc i hi 1 (hd (by decide)) (fun he => h (.inl he))
      have f := hc i hi 2 (hd (by decide)) (fun he => h (.inr he))
      fin_cases i <;> solve | decide | norm_num [A] at e | norm_num [A] at f
  · intro hc
    have e := hc 1 (by decide) 2 (by decide) (by decide)
    norm_num [B] at e

private lemma same_diagonals (i : Fin 7) :
    (A ^ 2) i i = (B ^ 2) i i ∧ (A ^ 3) i i = (B ^ 3) i i := by
  fin_cases i <;> norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, A, B]

private lemma same_blocks (i : Fin 7) (hi : i ∈ C) (j : Fin 7) (hj : j ∈ C) :
    (A ^ 2) i j = (B ^ 2) i j ∧ (A ^ 3) i j = (B ^ 3) i j := by
  simp [C] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, A, B]

end Blocks

/-- The principal square and cube, even with both full diagonals, do not suffice. -/
theorem local_obstruction :
    ∃ (S T : Matrix (Fin 7) (Fin 7) ℝ) (C : Finset (Fin 7)),
      Mutual S ∧ Mutual T ∧ Clique S C ∧ ¬ Complete T C ∧
      (∀ i, (S ^ 2) i i = (T ^ 2) i i ∧ (S ^ 3) i i = (T ^ 3) i i) ∧
      (∀ i ∈ C, ∀ j ∈ C, (S ^ 2) i j = (T ^ 2) i j ∧ (S ^ 3) i j = (T ^ 3) i j) :=
  ⟨Blocks.A, Blocks.B, Blocks.C, Blocks.binary.1, Blocks.binary.2,
    Blocks.disagree.1, Blocks.disagree.2, Blocks.same_diagonals, Blocks.same_blocks⟩

end CliqueScores
