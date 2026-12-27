module

public import BalancedExchange.Advance

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [DecidableEq E]
  [Fintype V] [Fintype B] [Fintype E] {x y : V ⊕ E → B} {L : Finset (Finset V)} {n : ℕ}

omit [DecidableEq B] [DecidableEq V] [DecidableEq E] [Fintype B] [Fintype V] [Fintype E] in
theorem penalty_zero {I : Type} (s : Finset I) (H : I → (V ⊕ E → B) → ℝ)
    (h : ∀ i, UnitPenalty (H i)) :
    (∑ i ∈ s, H i x) = 0 ↔ ∀ i ∈ s, H i x = 0 := by
  have eq := sum_eq_sum_iff_of_le (f := fun _ => (0:ℝ)) (g := fun i => H i x)
    (s := s) (fun i _ => (h i).nonneg x)
  simp only [sum_const_zero] at eq
  simpa only [eq_comm (a := (0:ℝ))] using eq

omit [DecidableEq E] [DecidableEq V] [Fintype B] [Fintype V] [Fintype E] in
theorem together_bit (x : V ⊕ E → B) (u v : V ⊕ E) :
    together x u v = 0 ∨ together x u v = 1 := by
  unfold together
  split <;> simp

omit [DecidableEq E] [DecidableEq V] [Fintype B] [Fintype V] [Fintype E] in
theorem atom_penalty (u v : V ⊕ E) :
    UnitPenalty (fun x : V ⊕ E → B => together x u v) := by
  intro x
  simp only [together]
  split <;> simp

omit [DecidableEq E] [DecidableEq V] [Fintype B] [Fintype V] [Fintype E] in
theorem together_iff (x : V ⊕ E → B) (u v : V ⊕ E) :
    together x u v = 1 ↔ x u = x v := by simp [together]

/-- Number of forbidden pairs that are internal to one label. -/
noncomputable def violations (allowed : E → V ⊕ E → Prop) (x : V ⊕ E → B) : ℝ := by
  classical
  exact ∑ e, ∑ v ∈ univ.filter (fun v => ¬allowed e v), together x (.inr e) v

omit [Fintype B] in
theorem violations_score (allowed : E → V ⊕ E → Prop) :
    EdgeScore (violations (B := B) allowed) := by
  classical
  unfold violations
  exact score_sum _ _ fun e => score_sum _ _ fun v => score_atom e v

omit [Fintype B] [DecidableEq E] [DecidableEq V] in
theorem violations_unit (allowed : E → V ⊕ E → Prop) :
    UnitPenalty (violations (B := B) allowed) := by
  classical
  unfold violations
  exact penalty_sum _ _ fun e => penalty_sum _ _ fun v => atom_penalty (.inr e) v

omit [Fintype B] [DecidableEq E] [DecidableEq V] in
theorem violations_zero (allowed : E → V ⊕ E → Prop) :
    violations allowed x = 0 ↔ ∀ e v, x (.inr e) = x v → allowed e v := by
  classical
  let D (e : E) := univ.filter fun v => ¬allowed e v
  let R (e : E) (y : V ⊕ E → B) := ∑ v ∈ D e, together y (.inr e) v
  have unit (e : E) : UnitPenalty (R e) := penalty_sum (D e)
    (fun v y => together y (.inr e) v) fun _ => atom_penalty _ _
  have inner (e : E) : R e x = 0 ↔ ∀ v, x (.inr e) = x v → allowed e v := by
    rw [show R e x = _ from rfl, penalty_zero (D e)
      (fun v y => together y (.inr e) v) (fun _ => atom_penalty _ _)]
    simp only [D, mem_filter, mem_univ, true_and, together]
    grind
  change (∑ e, R e x) = _ ↔ _
  rw [penalty_zero _ R unit]
  simp only [mem_univ, forall_const, inner]

end BalancedExchange
