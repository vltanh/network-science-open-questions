module

public import SparseColours.ObstructionCounts
public import SparseColours.TransferMean

@[expose] public section
open Filter
open scoped Classical
noncomputable section

namespace SparseColours

open Occ

/-- Confining a prefix to a fixed set of order proportional to the budget plus
one gives a lower bound on the probability of early failure. -/
theorem concentrated_subgraph (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r m : ℕ, C*(r+1) ≤ m → m ≤ n.choose 2 →
      C*(r+1) ≤ n → (((r:ℝ)+1)/n)^(C*(r+1)) ≤ failureProb (Fin n) q r m := by
  let Γ := longCap q 1
  let K := 4*Γ+4
  have hΓ : 16*q ≤ Γ := Nat.le_mul_of_pos_right _ (by omega : 0 < q+1+1)
  have hΓ' : 0 < Γ := by omega
  have hK : 4 ≤ K := by unfold K; omega
  refine ⟨2*Γ*K,by positivity,Eventually.of_forall ?_⟩
  intro n r m hm hmax hn
  let k := K*(r+1)
  let L := Γ*k
  have he : 2*Γ*K*(r+1) = 2*L := by unfold L k; ring
  rw [he] at hm hn ⊢
  have hk : 4*Γ+4 ≤ k := Nat.le_mul_of_pos_right K (Nat.succ_pos r)
  have hu : 4*(r+1) ≤ k := Nat.mul_le_mul_right _ hK
  have hkl : k ≤ L := Nat.le_mul_of_pos_left k hΓ'
  have ha : L ≤ lengthAll (Fin k) := by
    rw [lengthAll,Fintype.card_fin]
    exact (many_edges (by omega : 2*Γ+2 ≤ k)).le
  have hv : L ≤ lengthAll (Fin n) := by rw [lengthAll,Fintype.card_fin]; omega
  have hp := Obstruction.small_set (by omega : 0 < n) hk hu (le_refl L) (by omega)
    ha hv (by omega) (by omega : 2*q ≤ k) (by omega : r ≤ k) le_rfl
  rw [Nat.cast_add,Nat.cast_one] at hp
  exact hp.trans (failure_mono q (Fin n) r (by omega))

end SparseColours
