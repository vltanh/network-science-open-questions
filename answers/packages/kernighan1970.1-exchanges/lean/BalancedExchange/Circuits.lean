module

public import BalancedExchange.Routing

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}
  {A : Finset (Arc V B)}

omit [Fintype B] in
theorem link_cost (h : V → B → ℝ) (nn : 0 ≤ c S)
    (diff : countAt q S i - countAt p S i = through A S i) :
    c S * ((countAt q S i : ℝ)^2 - (countAt p S i : ℝ)^2) ≤
      onLink A (arcCost p c h) (groupArc S i) := by
  have eq : (countAt q S i : ℝ) = countAt p S i + (through A S i : ℝ) := by
    exact_mod_cast (show countAt q S i = countAt p S i + through A S i by omega)
  rw [eq, onLink, through, net]
  have f : arcCost p c h (groupArc S i true) = c S * (2 * (countAt p S i : ℝ) + 1) := rfl
  have b : arcCost p c h (groupArc S i false) = -(c S * (2 * (countAt p S i : ℝ) - 1)) := rfl
  rw [f,b]
  split_ifs <;> simp only [Int.cast_sub, Int.cast_one, Int.cast_zero] <;> linarith

theorem Realizes.penalty (eq : Realizes p q A) (sub : A ⊆ network L p)
    (cyc : Circulation (tailNode L) (headNode L) A) (h : V → B → ℝ)
    (nn : ∀ S ∈ L, 0 ≤ c S) :
    energy L c q - energy L c p ≤ ∑ S ∈ L, ∑ i, onLink A (arcCost p c h) (groupArc S i) := by
  rw [energy, energy, ← sum_sub_distrib]
  refine sum_le_sum fun S hs => ?_
  rw [← mul_sub, square, square, ← sum_sub_distrib, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa only [countAt, Int.cast_natCast] using link_cost h (nn S hs) (eq.load sub cyc hs i)

/-- A negative circulation yields a feasible improvement. At every
    cluster each count changes by at most one. See `lem:reroute`. -/
theorem reroute_cost (sub : A ⊆ network L p) (cyc : Circulation (tailNode L) (headNode L) A)
    (nn : ∀ S ∈ L, 0 ≤ c S) (h : V → B → ℝ) :
    ∃ q, Quotas p q ∧ (∀ S ∈ L, ∀ i, |countAt q S i - countAt p S i| ≤ 1) ∧
      loadCost L c h q - loadCost L c h p ≤ ∑ e ∈ A, arcCost p c h e := by
  obtain ⟨q, eq⟩ := reroute sub cyc
  refine ⟨q, eq.sizes sub cyc, ?_, ?_⟩
  · intro S hs i
    rw [eq.load sub cyc hs i, through, net]
    split_ifs <;> decide
  · rw [arc_sum sub, loadCost, loadCost, add_sub_add_comm, ← sum_sub_distrib]
    exact add_le_add (sum_le_sum fun v _ => (eq.cost h c v).symm.le) (eq.penalty sub cyc h nn)

/-- Either prices certify the optimum or a strict improvement exists
    with unit changes of cluster loads. See `thm:alternative`. -/
theorem alternative (lam : Hierarchy L) (nn : ∀ S ∈ L, 0 ≤ c S) (h : V → B → ℝ) (p : V → B) :
    (∃ π τ, Certificate L c h p π τ) ∨
    ∃ q, Quotas p q ∧ (∀ S ∈ L, ∀ i, |countAt q S i - countAt p S i| ≤ 1) ∧
      loadCost L c h q < loadCost L c h p := by
  by_cases ok : Conservative (network L p) (tailNode L) (headNode L) (arcCost p c h)
  · exact Or.inl (conservative_cert lam ok)
  · unfold Conservative at ok
    push Not at ok
    obtain ⟨A, sub, cyc, neg⟩ := ok
    obtain ⟨q, same, unit, drop⟩ := reroute_cost sub cyc nn h
    exact Or.inr ⟨q, same, unit, sub_neg.mp (drop.trans_lt neg)⟩

/-- These price inequalities characterize all same-quota minimizers.
    See `cor:prices`. -/
theorem certificate_iff (lam : Hierarchy L) (nn : ∀ S ∈ L, 0 ≤ c S) :
    (∃ π τ, Certificate L c h p π τ) ↔ ∀ q, Quotas p q → loadCost L c h p ≤ loadCost L c h q := by
  constructor
  · rintro ⟨_, _, cert⟩ q same
    exact certificate_sound nn cert same
  · intro best
    rcases alternative lam nn h p with ok | ⟨q, same, _, better⟩
    · exact ok
    · exact (not_lt_of_ge (best q same) better).elim

end BalancedExchange
