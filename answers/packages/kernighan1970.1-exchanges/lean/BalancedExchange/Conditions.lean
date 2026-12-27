module

public import BalancedExchange.Layouts

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {V B E : Type} [DecidableEq V] [DecidableEq B] [DecidableEq E]
  [Fintype V] [Fintype B] [Fintype E] {x y : V ⊕ E → B} {L : Finset (Finset V)} {n : ℕ}

/-- A condition enforced by a nonnegative exceptional edge score
    with a gap of at least one at every violation. -/
def Enforced (R : (V ⊕ E → B) → Prop) : Prop :=
  ∃ P : (V ⊕ E → B) → ℝ, EdgeScore P ∧ UnitPenalty P ∧ ∀ x, P x = 0 ↔ R x

omit [DecidableEq E] [DecidableEq V] [Fintype B] in
theorem enforce_all {I : Type} [Fintype I] {R : I → (V ⊕ E → B) → Prop}
    (h : ∀ i, Enforced (R i)) : Enforced (fun x => ∀ i, R i x) := by
  choose P cost unit ok using h
  exact ⟨_, score_sum univ P cost, penalty_sum _ P unit, fun x =>
    by rw [penalty_zero _ P unit]; simp only [mem_univ, forall_const, ok]⟩

omit [DecidableEq E] [DecidableEq V] [Fintype B] in
theorem Enforced.and {R S : (V ⊕ E → B) → Prop}
    (hr : Enforced R) (hs : Enforced S) : Enforced (fun x => R x ∧ S x) := by
  obtain ⟨P, a, u, f⟩ := hr
  obtain ⟨Q, b, v, g⟩ := hs
  refine ⟨_, a.add b, penalty_add u v, fun x => ?_⟩
  dsimp only
  rw [← f, ← g]
  have := u.nonneg x
  have := v.nonneg x
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h, k⟩; linarith

omit [Fintype B] in
theorem forbid (e : E) (v : V ⊕ E) (C : Prop) :
    Enforced (fun x : V ⊕ E → B => x (inr e) = x v → C) := by
  by_cases c : C
  · exact ⟨_, constant_score 0, fun _ => Or.inl rfl, by simp [c]⟩
  exact ⟨_, score_atom e v, atom_penalty _ _, by simp [c, together]⟩

omit [Fintype B] in
/-- A private client must remain with its owner unless the owner
    shares a label with its partner. See `lem:conditional`. -/
theorem owner_condition (e f : E) (v : V) :
    Enforced (fun x : V ⊕ E → B => x (inr e) ≠ x (inr f) → x (inl v) = x (inr e)) := by
  refine ⟨_, (((constant_score 1).sub (score_atom e (inl v))).add
    (score_atom f (inl v))).sub (score_atom e (inr f)), ?_, ?_⟩
  · intro x
    simp only [together]
    split_ifs <;> grind
  · intro x
    simp only [together]
    split_ifs <;> grind

end BalancedExchange
