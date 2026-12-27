module

public import BalancedExchange.Pool

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Fintype E]
  {p q : V → B} {a : V → ℝ} {w : V → V → ℝ} {c : Finset V → ℝ} {L : Finset (Finset V)}
  {U : Finset B} {n : ℕ} {r s : E → B} {z : V → E → ℝ} {k : E → E → ℝ}

theorem pool_square (U : Finset B) (p : V → B) (S : Finset V) :
    square p S = (∑ i ∈ U, (↑(#(S ∩ block p i)) : ℝ)^2) +
        square (pool U p) S - (↑(#(S ∩ block (pool U p) none)) : ℝ)^2 := by
  rw [square, ← sum_add_sum_compl U, square, Fintype.sum_option,
    sum_subtype Uᶜ (p := fun i => i ∉ U) (fun _ => mem_compl)]
  simp only [pool_block]
  ring

theorem pool_saving (fixed : ∀ i ∈ U, block p i = block q i)
    (L : Finset (Finset V)) (c : Finset V → ℝ) :
    energy L c p - energy L c q = energy L c (pool U p) - energy L c (pool U q) := by
  simp only [energy, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [pool_square U p, pool_square U q, same_blanks fixed, sum_congr rfl
    (show ∀ i ∈ U, (↑(#(S ∩ block p i)) : ℝ)^2 = (↑(#(S ∩ block q i)) : ℝ)^2 by
      intro i hi; rw [fixed i hi])]
  ring

omit [DecidableEq V] [Fintype B] in
theorem fee_constant (fixed : ∀ i ∈ U, block p i = block q i)
    (sr : ∀ e, r e ∈ U) (v : V) (n : ℕ) (a : V → ℝ) (z : V → E → ℝ) :
    residualFee a z r n v (p v) = residualFee a z r n v (q v) := by
  by_cases hit : p v ∈ U
  · have eq : q v = p v := by rw [← in_block, ← fixed _ hit, in_block]
    rw [eq]
  have miss : q v ∉ U := by
    intro h
    have eq : p v = q v := by rw [← in_block, fixed _ h, in_block]
    exact hit (eq ▸ h)
  rw [residualFee, residualFee, vacant sr hit, vacant sr miss]

/-- If the special blocks are identical, the cut difference is exactly
    the energy difference after pooling them. See `lem:pool-cost`. -/
theorem pool_cost (rep : Represents w a L c) (hp : Balanced (Sum.elim p r) n)
    (hq : Balanced (Sum.elim q r) n) (sr : ∀ e, r e ∈ U)
    (fixed : ∀ i ∈ U, block p i = block q i) (z : V → E → ℝ) (k : E → E → ℝ) :
    cut (combined w z k) (Sum.elim p r) - cut (combined w z k) (Sum.elim q r) =
      energy L c (pool U p) - energy L c (pool U q) := by
  rw [residual_difference rep hp hq, loadCost, loadCost,
    sum_congr rfl (fun v _ => fee_constant fixed sr v n a z),
    add_sub_add_left_eq_sub, pool_saving fixed]

end BalancedExchange
