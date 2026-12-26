module

public import CliqueScores.Noise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

open Matrix

namespace CliqueScores

private noncomputable def X : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 1, 1, 1, 1;
     1, 0, 1, 0, 0;
     1, 1, 0, 0, 0;
     1, 0, 0, 0, 1;
     1, 0, 0, 1, 0]

private noncomputable def Y : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 1, 1, 1, 1;
     1, 0, 0, 1, 0;
     1, 0, 0, 0, 1;
     1, 1, 0, 0, 0;
     1, 0, 1, 0, 0]

private def triangle : Finset (Fin 5) := {0, 1, 2}

private lemma witness_binary : Mutual X ∧ Mutual Y := by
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

private lemma witness_clique : Clique X triangle ∧ ¬ Clique Y triangle := by
  constructor
  · refine ⟨by decide, ?_, ?_⟩
    · intro i hi j hj hij
      simp [triangle] at hi hj
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first | rfl | contradiction
    · intro D hd hc
      refine Finset.Subset.antisymm ?_ hd
      intro i hi
      by_cases h : i = 1
      · simp [triangle, h]
      have e := hc i hi 1 (hd (by decide)) h
      fin_cases i <;> first | decide | norm_num [X] at e
  · intro hc
    have e := hc.2.1 1 (by decide) 2 (by decide) (by decide)
    norm_num [Y] at e

private lemma squares : X ^ 2 = Y ^ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sq, Matrix.mul_apply, Fin.sum_univ_succ, X, Y]

private lemma stable : (X - Y) * X ^ 2 = X - Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sq, Matrix.mul_apply, Fin.sum_univ_succ, X, Y]

private lemma odd_difference (j : ℕ) :
    X ^ (j + j + 1) - Y ^ (j + j + 1) = X - Y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j.succ + j.succ + 1 = j + j + 1 + 2 by omega, pow_add, pow_add Y,
      ← squares, ← Matrix.sub_mul, ih, stable]

/-- At the closed half-unit radius the same observation can encode distinct clique families. -/
theorem sharp_half {d : ℕ} (he : Even d) :
    ∃ (S T W : Matrix (Fin 5) (Fin 5) ℝ) (C : Finset (Fin 5)),
      Mutual S ∧ Mutual T ∧ Clique S C ∧ ¬ Clique T C ∧
      (∀ i j, |W i j - (S ^ (d + 1)) i j| ≤ 1 / 2) ∧
      (∀ i j, |W i j - (T ^ (d + 1)) i j| ≤ 1 / 2) := by
  obtain ⟨k, rfl⟩ := he
  let p := k + k + 1
  let W := (1 / 2 : ℝ) • (X ^ p + Y ^ p)
  obtain ⟨hx, hy⟩ := witness_binary
  obtain ⟨hc, hn⟩ := witness_clique
  have hz (i j : Fin 5) : |(X ^ p) i j - (Y ^ p) i j| ≤ 1 := by
    rw [← Matrix.sub_apply, odd_difference, Matrix.sub_apply]
    rcases hx.2.2 i j with a|a <;> rcases hy.2.2 i j with b|b <;> norm_num [a, b]
  refine ⟨X, Y, W, triangle, hx, hy, hc, hn, ?_, ?_⟩
  · intro i j
    obtain ⟨ha, hb⟩ := abs_le.mp (hz i j)
    change |W i j - (X ^ p) i j| ≤ 1 / 2
    simp only [W, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i j
    obtain ⟨ha, hb⟩ := abs_le.mp (hz i j)
    change |W i j - (Y ^ p) i j| ≤ 1 / 2
    simp only [W, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end CliqueScores
