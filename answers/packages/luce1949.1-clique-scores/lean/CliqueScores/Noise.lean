module

public import CliqueScores.Scores
import Mathlib.Tactic.Linarith

public section

open Matrix

namespace CliqueScores

variable {V : Type*} [Fintype V] [DecidableEq V] {S W : Matrix V V ℝ}

private lemma entries_integral (hS : Mutual S) (p : ℕ) (i j : V) :
    ∃ a : ℤ, (S ^ p) i j = (a : ℝ) := by
  induction p generalizing i j with
  | zero =>
    by_cases h : i = j
    · exact ⟨1, by simp [h]⟩
    exact ⟨0, by simp [h]⟩
  | succ p ih =>
    have he (z : V) : ∃ a : ℤ, (S ^ p) i z * S z j = (a : ℝ) := by
      obtain ⟨a, ha⟩ := ih i z
      rcases hS.2.2 z j with h|h
      · exact ⟨0, by simp [h]⟩
      exact ⟨a, by rw [h, mul_one, ha]⟩
    choose a ha using he
    exact ⟨∑ z, a z, by rw [pow_succ, Matrix.mul_apply]; simp [ha]⟩

/-- Rounding the measured entries corrects strict sub-half errors. -/
theorem round_power (hS : Mutual S) {p : ℕ}
    (h : ∀ i j, |W i j - (S ^ p) i j| < 1 / 2) : rounded W = S ^ p := by
  ext i j
  obtain ⟨a, ha⟩ := entries_integral hS p i j
  obtain ⟨hl, hu⟩ := abs_lt.mp (h i j)
  have hr : round (W i j) = a := round_eq_iff.mpr ⟨by linarith, by linarith⟩
  simp [rounded, hr, ha]

theorem from_measurements (hS : Mutual S) {d : ℕ} (he : Even d)
    (h : ∀ i j, |W i j - (S ^ (d + 1)) i j| < 1 / 2) (C : Finset V) :
    Selects (filterMatrix (rounded W) d) C ↔ Clique S C := by
  rw [round_power hS h]
  exact from_power hS he C

end CliqueScores
