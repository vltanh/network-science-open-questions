module

public import MayerRatios.GhostDeleteSum

@[expose] public section

namespace MayerRatios.Ghost

open Finset
open scoped Classical
noncomputable section

/-- Deletion of temporary leaves, tilted by a nonincreasing function of the leaf count. -/
theorem deletion {ι : Type} [Fintype ι] {d : ℕ} {f g : Space d → ℝ} (hf : Repulsive f) (hg : Gate g)
    (n : ℕ) (hn : n ≤ Fintype.card ι) (b : ℕ → ℝ) (hb : Antitone b) :
    (∑ t : Tree ι, b #t.leaves * face t f g n) ≤
      ((Fintype.card ι).choose n : ℝ) * ((n:ℝ)+1)^(Fintype.card ι-n) *
        ∑ t : Tree (Fin n), b #t.leaves * Profile.amount t f g := by
  have hN : Fintype.card ι = n + (Fintype.card ι - n) := (Nat.add_sub_of_le hn).symm
  rw [Delete.reorder]
  refine (sum_le_sum fun S hS =>
    Delete.fixed_set S hN (mem_powersetCard.mp hS).2 hf hg b hb).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,mul_assoc]

end
end MayerRatios.Ghost
