module

public import BalancedExchange.PoolRadius

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Fintype E]
  {p q : V → B} {a : V → ℝ} {w : V → V → ℝ} {c : Finset V → ℝ} {L : Finset (Finset V)}
  {U : Finset B} {n : ℕ} {r s : E → B} {z : V → E → ℝ} {k : E → E → ℝ}

variable [DecidableEq E] {x y : V ⊕ E → B}

/-- Every balanced target can be matched in cost within d n² edits
    if swaps between exception-free blocks are stable. See `thm:proximity`. -/
theorem proximity (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hx : Balanced x n) (hy : Balanced y n)
    (stable : ∀ u v, (∀ e, x (.inl u) ≠ x (.inr e)) → (∀ e, x (.inl v) ≠ x (.inr e)) →
      cut (combined w z k) x ≤ cut (combined w z k) (exchange x (.inl u) (.inl v))) :
    ∃ t, Balanced t n ∧ cut (combined w z k) t ≤ cut (combined w z k) y ∧
      edits x t ≤ Fintype.card E * n^2 := by
  let r (e : E) := x (.inr e)
  let p (v : V) := x (.inl v)
  obtain ⟨U, σ, hu, sr, ss⟩ := align_support r (fun e => y (.inr e))
  by_cases ne : Nonempty {i : B // i ∉ U}
  · let q (v : V) := σ (y (.inl v))
    let s (e : E) := σ (y (.inr e))
    have xp : x = Sum.elim p r := by funext v; cases v <;> rfl
    have yq : σ ∘ y = Sum.elim q s := by funext v; cases v <;> rfl
    have hq := rename_size hy σ
    rw [yq] at hq
    rw [xp] at hx stable ⊢
    rw [← rename_cut (combined w z k) y σ, yq]
    obtain ⟨a, L, c, lam, pos, rep⟩ := positive_representation sym four
    exact pooled_target lam pos rep hx hq sr ss hu stable
  · have all : U = univ := eq_univ_of_forall fun i => by
      by_contra h
      exact ne ⟨i, h⟩
    rw [all, card_univ] at hu
    have tot := total_blocks x
    simp only [hx _, sum_const, card_univ, smul_eq_mul] at tot
    refine ⟨y, hy, le_rfl, (card_le_univ _).trans ?_⟩
    rw [← tot]
    exact Nat.mul_le_mul hu (by rw [pow_two]; exact Nat.le_mul_self n)

end BalancedExchange
