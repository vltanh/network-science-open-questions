module

public import BalancedExchange.Phases

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}
  {E : Type} [Fintype E] [DecidableEq E] {r : E → B} {n : ℕ}
  {w : V → V → ℝ} {z : V → E → ℝ} {k : E → E → ℝ} {a : V → ℝ}

-- BEGIN DELETION DEFINITIONS
/-- The ordinary, crossing and exceptional entries of a symmetric matrix. -/
def combined (w : V → V → ℝ) (z : V → E → ℝ) (k : E → E → ℝ) :
    V ⊕ E → V ⊕ E → ℝ
  | .inl u, .inl v => w u v
  | .inl u, .inr e => z u e
  | .inr e, .inl u => z u e
  | .inr e, .inr d => k e d

/-- The unary coefficient for each ordinary assignment under a fixed
    placement of the exceptional vertices. -/
def residualFee (a : V → ℝ) (z : V → E → ℝ) (r : E → B) (n : ℕ) (v : V) (i : B) : ℝ :=
  -2 * ((n : ℝ) - #(block r i)) * a v - 2 * ∑ e ∈ block r i, z v e

/-- Representatives of the feasible placements up to renaming the labels. -/
def Covers (R : Finset (E → B)) (n : ℕ) : Prop :=
  ∀ e : E → B, (∀ i, #(block e i) ≤ n) → ∃ r ∈ R, ∃ σ : Equiv.Perm B, e = σ ∘ r
-- END DELETION DEFINITIONS

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem joined_size (p : V → B) (r : E → B) (i : B) :
    #(block (Sum.elim p r) i) = #(block p i) + #(block r i) := by
  have eq : block (Sum.elim p r) i = (block p i).disjSum (block r i) := by
    ext x
    cases x <;> simp [in_block]
  rw [eq, card_disjSum]

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem fixed_size (hp : Balanced (Sum.elim p r) n) :
    Balanced (Sum.elim q r) n ↔ Quotas p q := by
  constructor
  · intro hq i
    have h := hp i
    have g := hq i
    rw [joined_size] at h g
    omega
  · intro same i
    rw [joined_size, ← same i, ← joined_size, hp]

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem join_cut (w : V → V → ℝ) (z : V → E → ℝ) (k : E → E → ℝ) (p : V → B) (r : E → B) :
    cut (combined w z k) (Sum.elim p r) = cut w p + cut k r +
      2 * ∑ v, ∑ e, if p v = r e then 0 else z v e := by
  conv => lhs; simp only [cut, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, combined, sum_add_distrib]
  have flip : (∑ e, ∑ v, if r e = p v then 0 else z v e) =
      ∑ v, ∑ e, if p v = r e then 0 else z v e := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> grind
  rw [two_mul, add_add_add_comm (cut w p), add_comm (cut k r)]
  congr 2

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem cross_cost (p : V → B) (r : E → B) (z : V → E → ℝ) :
    (∑ v, ∑ e, if p v = r e then 0 else z v e) =
      (∑ v, ∑ e, z v e) - ∑ v, ∑ e ∈ block r (p v), z v e := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun _ _ => ?_
  rw [block, sum_filter, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> grind

end BalancedExchange
