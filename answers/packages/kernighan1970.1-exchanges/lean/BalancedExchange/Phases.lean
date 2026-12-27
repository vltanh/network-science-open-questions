module

public import BalancedExchange.Binary

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}

omit [DecidableEq V] [Fintype B] in
theorem Quotas.trans {r : V → B} (a : Quotas p q) (b : Quotas q r) : Quotas p r :=
  fun i => (a i).trans (b i)

theorem improvement_length (b : Finset V → ℕ) (d : V → B → ℕ) (m : ℕ)
    (path : ℕ → V → B) (decrease : ∀ t < m, Quotas (path t) (path (t+1)) ∧
      bitsCost L b d (path (t+1)) < bitsCost L b d (path t)) :
    Quotas (path 0) (path m) ∧ (m:ℝ) ≤ bitsCost L b d (path 0) - bitsCost L b d (path m) := by
  induction m with
  | zero => exact ⟨fun _ => rfl, by simp⟩
  | succ m ih =>
    obtain ⟨same, le⟩ := ih fun t h => decrease t (by omega)
    obtain ⟨last, lt⟩ := decrease m (by omega)
    obtain ⟨u, hu⟩ := integer_cost L b d (path m)
    obtain ⟨v, hv⟩ := integer_cost L b d (path (m+1))
    rw [hu, hv] at lt
    have one : (v:ℝ) + 1 ≤ u := by
      exact_mod_cast (show v + 1 ≤ u from Nat.cast_lt.mp lt)
    refine ⟨same.trans last, ?_⟩
    rw [Nat.cast_succ, hv]
    linarith

/-- Bit scaling bounds the number of improvements in a phase,
    independently of which improving moves are chosen. See `lem:phase`. -/
theorem phase (L : Finset (Finset V)) (b : Finset V → ℕ) (d : V → B → ℕ)
    (m : ℕ) (path : ℕ → V → B)
    (best : ∀ q, Quotas (path 0) q → truncatedCost L b d (path 0) ≤ truncatedCost L b d q)
    (decrease : ∀ t < m, Quotas (path t) (path (t+1)) ∧
      bitsCost L b d (path (t+1)) < bitsCost L b d (path t)) :
    m ≤ Fintype.card V + #L * (Fintype.card V)^2 := by
  obtain ⟨same, le⟩ := improvement_length b d m path decrease
  have upper := (bit_bound L b d (path 0)).2
  have lower := (bit_bound L b d (path m)).1
  have here := best _ same
  have max : (m:ℝ) ≤ Fintype.card V + (#L:ℝ) * (Fintype.card V : ℝ)^2 := by linarith
  exact_mod_cast max

end BalancedExchange
