module

public import CutFactors.Greedy

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutFactors

variable {V : Type} [Fintype V]

private theorem pair_of_two (a b : ℕ) (h : a + b = 2) :
    pair a + pair b = if b = 1 then 0 else 2 := by
  have he : a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 1 ∨ a = 2 ∧ b = 0 := by omega
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The profile gap occurs already on two clusters in each tree. See `thm:sharp`. -/
theorem sharp :
    ∃ (M : Fin 2 → Fin 2 → ℕ), Greedy ![2,2] ![3,1] M ∧
      score M = 2 ∧ profile 4 ![2,2] ![3,1] = 3 ∧
      ∀ A : Fin 2 → Fin 2 → ℕ, row A = ![2,2] → col A = ![3,1] → score A ≤ 2 := by
  have e : (univ : Finset (Fin 2)) = {0,1} := by decide
  have all : ∀ A : Fin 2 → Fin 2 → ℕ, row A = ![2,2] → col A = ![3,1] → score A ≤ 2 := by
    intro A hr hc
    have r := congrFun hr 0
    have s := congrFun hr 1
    have c := congrFun hc 1
    simp [row, col, e] at r s c
    simp [score, pairs, e, pair_of_two _ _ r, pair_of_two _ _ s]
    split_ifs <;> omega
  have hu : profile 4 ![2,2] ![3,1] = 3 := by decide
  obtain ⟨M, hm⟩ := greedy_exists ![2,2] ![3,1] (by decide)
  obtain ⟨hr, hc, low⟩ := greedy_bound 4 hm
  have high := all M hr hc
  exact ⟨M, hm, by omega, hu, all⟩

end CutFactors
