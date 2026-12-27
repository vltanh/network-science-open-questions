module

public import StrictExchange.Unions

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X P B : Type} {π : Equiv.Perm (X × P)}

variable [Fintype P]

variable [Fintype X]

omit [Fintype X] [Fintype P] in
theorem whole_same {x z : X → B} : Same (whole P x) (whole P z) ↔ Same x z := by
  constructor
  · rintro ⟨σ,e⟩
    exact ⟨σ, funext fun u => congrFun e (u,spare P,spare P,false)⟩
  · rintro ⟨σ,rfl⟩
    exact ⟨σ,rfl⟩

variable [Fintype B]

/-- If the wire optimum is at most one contact better than the
    initial cost, simulation recovers the entire sublevel set.
    See `thm:recover`. -/
theorem recover {π : Equiv.Perm (X × P)} {L : SimpleGraph (Fiber X P)} {n : ℕ}
    (sim : Simulation π L) (x : X → B)
    (lower : ∀ z : X → B, Balanced z n → wireCost π x - 1 ≤ wireCost π z)
    (y : Fiber X P → B) :
    (Balanced y (n * factor P) ∧ cost L y ≤ cost L (whole P x)) ↔
    ∃ z, Balanced z n ∧ wireCost π z ≤ wireCost π x ∧ y = whole P z := by
  rw [sim.exact_cost]
  constructor
  · rintro ⟨bal,good⟩
    have uniform : ¬ Mixed y := by
      intro mixed
      obtain ⟨z,bz,_,e⟩ := sim.round y bal mixed
      have := lower z bz
      omega
    obtain ⟨z,rfl⟩ := whole_of_uniform uniform
    rw [sim.exact_cost] at good
    exact ⟨z, (whole_balanced _).mp bal, by omega, rfl⟩
  · rintro ⟨z,bz,e,rfl⟩
    rw [whole_balanced, sim.exact_cost]
    exact ⟨bz, by omega⟩

end StrictExchange
end
