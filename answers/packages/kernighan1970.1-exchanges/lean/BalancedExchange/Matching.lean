module

public import BalancedExchange.Charge

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p : V → B} {i j : B} {n : ℕ} {U W : Finset V} {g : B → B → ℝ}
  {L : Finset (Finset V)} {c : Finset V → ℝ} {w : V → V → ℝ} {a : V → ℝ}

/-- Matching all vertices in a block pair bounds total discrepancy
    from the individual swap bounds at the given partition.
    See `lem:matching`. -/
theorem residual_bound (lam : Hierarchy L) {b : ℝ}
    (bound : ∀ u v, p u = i → p v = j → energy L c p - energy L c (exchange p u v) ≤ b)
    (ne : i ≠ j)
    (us : U ⊆ block p i) (ws : W ⊆ block p j) (sizes : #U = #W)
    (same : ∀ S ∈ L, Between (delta (block p i) (block p j) S) (delta U W S)) :
    2 * budget L c (block p i) (block p j) U W ≤ (#U : ℝ) * b := by
  induction U using Finset.strongInductionOn generalizing W with
  | _ U ih =>
    by_cases u0 : U.Nonempty
    · have v0 := card_pos.mp (sizes ▸ card_pos.mpr u0 : 0 < #W)
      obtain ⟨u, hu, v, hv, step_ok⟩ := choose_pair lam u0 v0
      have ui := in_block.mp (us hu)
      have vj := in_block.mp (ws hv)
      have drop := budget_drop L c ui vj ne hu hv same step_ok
      have score := bound u v ui vj
      rw [← drop] at score
      have sizes' : #(U.erase u) = #(W.erase v) := by
        rw [card_erase_of_mem hu, card_erase_of_mem hv, sizes]
      have small := ih _ (erase_ssubset hu) ((erase_subset _ _).trans us)
        ((erase_subset _ _).trans ws) sizes' (fun S hs => by
          rw [residual S hu hv]
          exact between_sub (same S hs) (step_ok S hs))
      have ct : (#U : ℝ) = ↑(#(U.erase u)) + (1 : ℝ) := by
        exact_mod_cast (card_erase_add_one hu).symm
      rw [ct, add_mul, one_mul]
      linarith
    · have nil := not_nonempty_iff_eq_empty.mp u0
      have nil' := card_eq_zero.mp (sizes ▸ (nil ▸ card_empty) : #W = 0)
      simp [nil, nil', budget, charge, delta]

theorem pair_bound (h : Represents w a L c) (lam : Hierarchy L)
    (hp : Balanced p n) (bound : Bounds w p g)
    (pos : 0 ≤ g i j) :
    2 * budget L c (block p i) (block p j) (block p i) (block p j) ≤ (n : ℝ) * g i j := by
  by_cases ne : i = j
  · subst j
    simp only [budget, delta, sub_self, charge, abs_zero, Int.cast_zero, zero_mul,
      mul_zero, sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) pos
  · rw [← hp i]
    have bd (u v : V) (ui : p u = i) (vj : p v = j) :
        energy L c p - energy L c (exchange p u v) ≤ g i j := by
      rw [← ui, ← vj, ← cost_difference h hp (balanced_exchange hp u v)]
      exact bound u v
    apply residual_bound lam bd ne Subset.rfl Subset.rfl (by rw [hp i, hp j])
    intro S _
    unfold Between
    omega

end BalancedExchange
