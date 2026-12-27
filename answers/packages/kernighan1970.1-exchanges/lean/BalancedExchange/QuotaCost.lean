module

public import BalancedExchange.Pieces

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}
  {E : Type} [Fintype E] [DecidableEq E] {r : E → B} {n : ℕ}
  {w : V → V → ℝ} {z : V → E → ℝ} {k : E → E → ℝ} {a : V → ℝ}

omit [DecidableEq V] [DecidableEq E] in
theorem weighted_size (hp : Balanced (Sum.elim p r) n) (a : V → ℝ) :
    (∑ i, 2 * (#(block p i):ℝ) * ∑ v ∈ block p i, a v) =
    ∑ v, 2 * ((n:ℝ) - #(block r (p v))) * a v := by
  rw [← reindex p (fun v => 2 * ((n:ℝ) - #(block r (p v))) * a v)]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have h : (#(block p i):ℝ) + #(block r i) = n := by
    exact_mod_cast (joined_size p r i).symm.trans (hp i)
  rw [in_block.mp hv, ← h]
  ring

omit [DecidableEq E] in
theorem split_formula (rep : Represents w a L c) (hp : Balanced (Sum.elim p r) n)
    (z : V → E → ℝ) (k : E → E → ℝ) :
    cut (combined w z k) (Sum.elim p r) =
      ((∑ u, ∑ v, template a L c u v) + cut k r + 2 * ∑ v, ∑ e, z v e) +
        loadCost L c (residualFee a z r n) p := by
  rw [join_cut, cross_cost, off_diagonal rep, internal]
  simp only [block_cost, sum_sub_distrib]
  rw [weighted_size hp, sum_comm (s := univ) (t := L)]
  simp only [loadCost, energy, square, residualFee, sum_sub_distrib, neg_mul,
    sum_neg_distrib, ← Finset.mul_sum]
  ring

omit [DecidableEq E] in
/-- Fixed placements leave a unary term and a sum of ordinary
    squared loads. See `lem:quota-cost`. -/
theorem residual_difference (rep : Represents w a L c) (hp : Balanced (Sum.elim p r) n)
    (hq : Balanced (Sum.elim q r) n) (z : V → E → ℝ) (k : E → E → ℝ) :
    cut (combined w z k) (Sum.elim p r) - cut (combined w z k) (Sum.elim q r) =
      loadCost L c (residualFee a z r n) p - loadCost L c (residualFee a z r n) q := by
  rw [split_formula rep hp, split_formula rep hq]
  ring

omit [DecidableEq E] in
theorem grouped_price (rep : Represents w a L c) (lam : Hierarchy L)
    (nn : ∀ S ∈ L, 0 ≤ c S) (hp : Balanced (Sum.elim p r) n) (z : V → E → ℝ) (k : E → E → ℝ) :
    (∃ π τ, Certificate L c (residualFee a z r n) p π τ) ↔
      ∀ q, Balanced (Sum.elim q r) n →
        cut (combined w z k) (Sum.elim p r) ≤ cut (combined w z k) (Sum.elim q r) := by
  rw [certificate_iff lam nn]
  constructor
  · intro opt q hq
    rw [← sub_nonpos, residual_difference rep hp hq, sub_nonpos]
    exact opt q ((fixed_size hp).mp hq)
  · intro opt q same
    have hq := (fixed_size hp).mpr same
    rw [← sub_nonpos, ← residual_difference rep hp hq z k, sub_nonpos]
    exact opt q hq

end BalancedExchange
