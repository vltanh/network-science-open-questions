module

public import BalancedExchange.QuotaCost

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}
  {E : Type} [Fintype E] [DecidableEq E] {r : E → B} {n : ℕ}
  {w : V → V → ℝ} {z : V → E → ℝ} {k : E → E → ℝ} {a : V → ℝ}

omit [DecidableEq V] in
theorem total_blocks (p : V → B) : ∑ i, #(block p i) = Fintype.card V := by
  simpa [block] using sum_card_fiberwise_eq_card_filter univ univ p

omit [DecidableEq V] in
theorem allocate (t : B → ℕ) (total : Fintype.card V = ∑ i, t i) :
    ∃ p : V → B, ∀ i, #(block p i) = t i := by
  classical
  let e : V ≃ Σ i, Fin (t i) := Fintype.equivOfCardEq (by simp [total, Fintype.card_sigma])
  refine ⟨fun v => (e v).1, fun i => ?_⟩
  let f (j : Fin (t i)) := e.symm ⟨i, j⟩
  have inj : Function.Injective f := by
    intro x y eq
    exact eq_of_heq (Sigma.mk.inj (e.symm.injective eq)).2
  have eq : block (fun v => (e v).1) i = univ.image f := by
    ext v
    rw [in_block, mem_image]
    constructor
    · intro h
      refine ⟨h ▸ (e v).2, mem_univ _, ?_⟩
      subst i
      simp [f]
    · rintro ⟨j, _, rfl⟩
      simp [f]
  rw [eq, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

omit [DecidableEq V] [DecidableEq E] in
theorem feasible {x : V ⊕ E → B} (hx : Balanced x n) (fits : ∀ i, #(block r i) ≤ n) :
    ∃ p : V → B, Balanced (Sum.elim p r) n := by
  let t := fun i => n - #(block r i)
  have h : (∑ i, t i) + Fintype.card E = Fintype.card V + Fintype.card E := by
    rw [← Fintype.card_sum, ← total_blocks x, ← total_blocks r, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.sub_add_cancel (fits i)).trans (hx i).symm
  obtain ⟨p, hp⟩ := allocate (V := V) t (by omega)
  refine ⟨p, fun i => ?_⟩
  rw [joined_size, hp]
  exact Nat.sub_add_cancel (fits i)

omit [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] in
theorem extend_names (e r : E → B) (eq : ∀ u v, r u = r v ↔ e u = e v)
    (A : Finset E) : ∃ σ : Equiv.Perm B, ∀ v ∈ A, e v = σ (r v) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert u A hu ih =>
    obtain ⟨σ, ok⟩ := ih
    refine ⟨σ.trans (Equiv.swap (σ (r u)) (e u)), fun v hv => ?_⟩
    rcases mem_insert.mp hv with rfl | mem
    · simp
    by_cases same : r u = r v
    · rw [← (eq u v).mp same, ← same]
      simp
    · have ne := (eq u v).not.mp same
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
        (show σ (r v) ≠ σ (r u) from fun e => same (σ.injective e.symm))
        (by rw [← ok v mem]; exact Ne.symm ne)]
      exact ok _ mem

omit [DecidableEq E] [Fintype B] [DecidableEq B] in
theorem same_groups (e r : E → B) :
    (∀ u v, r u = r v ↔ e u = e v) ↔ ∃ σ : Equiv.Perm B, e = σ ∘ r := by
  constructor
  · intro eq
    obtain ⟨σ, ok⟩ := extend_names e r eq univ
    exact ⟨σ, funext fun v => ok v (mem_univ _)⟩
  · rintro ⟨σ, rfl⟩ u v
    simp

end BalancedExchange
