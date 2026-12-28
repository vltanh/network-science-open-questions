module

public import PrefixTransport.Sums

@[expose] public section
open Finset
noncomputable section

namespace PrefixTransport

private def grid (P : Problem) : Table
  | 0, _ => 0
  | _ + 1, 0 => 0
  | i + 1, j + 1 =>
      min (grid P i (j + 1) + P.a i)
        (min (grid P (i + 1) j + P.b j) (grid P (P.g i) (j + 1) + P.cap i j))
termination_by i j => i + j
decreasing_by
  · omega
  · omega
  · have := P.first i
    omega

private theorem grid_spec (P : Problem) : Recurrence P (grid P) := by
  refine ⟨fun j => by rw [grid], ?_, ?_⟩
  · intro i
    cases i <;> rw [grid]
  · intro i _ j _
    rw [grid]

private theorem shift (x d a b c : ℝ) :
    x = min a (min b c) ↔ d + x = min (d + a) (min (d + b) (d + c)) := by
  rw [← add_min, ← add_min, add_right_inj]

private theorem prefix_step (P : Problem) (x : Table) (i j : ℕ) :
    x i j = min (P.a i - row x i j) (min (P.b j - col x i j)
      (P.cap i j - (slab x (P.g i) i (j + 1) + row x i j))) ↔
    total x (i + 1) (j + 1) = min (total x i (j + 1) + P.a i)
      (min (total x (i + 1) j + P.b j) (total x (P.g i) (j + 1) + P.cap i j)) := by
  let d := total x i (j + 1) + total x (i + 1) j - total x i j
  have h₁ : d + (P.a i - row x i j) = total x i (j + 1) + P.a i := by
    dsimp only [d]
    rw [total_row]
    ring
  have h₂ : d + (P.b j - col x i j) = total x (i + 1) j + P.b j := by
    dsimp only [d]
    rw [total_col]
    ring
  have h₃ : d + (P.cap i j - (slab x (P.g i) i (j + 1) + row x i j)) =
      total x (P.g i) (j + 1) + P.cap i j := by
    dsimp only [d]
    rw [total_slab _ _ _ _ (P.first i), total_row x i j]
    ring
  rw [shift _ d, h₁, h₂, h₃, total_cell x i j]

/-- The residual rule exists and is equivalent to the cumulative recurrence. See `lem:prefix`. -/
theorem cumulative (P : Problem) :
    (∃ x, Greedy P x) ∧ ∀ x, Greedy P x ↔ Recurrence P (total x) := by
  have he (x : Table) : Greedy P x ↔ Recurrence P (total x) := by
    constructor
    · intro h
      exact ⟨left_total x, bottom_total x, fun i hi j hj => (prefix_step P x i j).mp (h i hi j hj)⟩
    · intro h i hi j hj
      exact (prefix_step P x i j).mpr (h.2.2 i hi j hj)
  refine ⟨?_, he⟩
  have hg := grid_spec P
  have hm := mixed_total _ hg.1 hg.2.1
  exact ⟨_, (he _).mpr (hm.symm ▸ hg)⟩

end PrefixTransport
