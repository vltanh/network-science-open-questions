module

public import StrictExchange.Transposition

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

def opposite : Equiv.Perm (Bool × Unit) where
  toFun x := (!x.1,x.2)
  invFun x := (!x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem opposite_cost {z : Bool → Bool} (bal : Balanced z 1) : wireCost opposite z = 2 := by
  have diff : z true ≠ z false := by
    intro same
    have f := bal (z false)
    simp [load, same, bit] at f
  rw [wireCost, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [opposite, diff, diff.symm]

theorem balanced_swap {X B : Type} [Fintype X] {x : X → B} {n : ℕ}
    (bal : Balanced x n) (u v : X) : Balanced (x ∘ Equiv.swap u v) n := by
  intro i
  exact (Equiv.sum_comp (Equiv.swap u v) (fun w => bit (x w = i))).trans (bal i)

/-- For an exchange of singleton ports, the saving in the simulation
    theorem is best possible for every realizing graph.
    See `thm:sharp-round`. -/
theorem sharp_rounding :
    ∃ π : Equiv.Perm (Bool × Unit), ∀ L, Simulation π L →
      ∃ y : Fiber Bool Unit → Bool, Balanced y (1 * factor Unit) ∧ Mixed y ∧
        ∀ z : Bool → Bool, Balanced z 1 → cost L y = 2 * wireCost π z + 4 := by
  refine ⟨opposite, ?_⟩
  intro L sim
  have bal : Balanced (id : Bool → Bool) 1 := fun i => by cases i <;> simp [load]
  have cut := sim.exact_cost (id : Bool → Bool)
  rw [opposite_cost bal] at cut
  obtain ⟨u,v,_,_,val⟩ := matched_swap L sim.cubic.1 (whole Unit (id : Bool → Bool))
    (sim.matching _) (by omega)
  let y := whole Unit (id : Bool → Bool) ∘ @Equiv.swap _ (Classical.typeDecidableEq _) u v
  have good : Balanced y (1 * factor Unit) :=
    balanced_swap ((whole_balanced _).mpr bal) u v
  have total : cost L y = 8 := val.trans (by rw [cut]; rfl)
  refine ⟨y,good,?_,?_⟩
  · by_contra no
    obtain ⟨z,eq⟩ := whole_of_uniform no
    rw [eq] at good total
    rw [sim.exact_cost, opposite_cost ((whole_balanced _).mp good)] at total
    omega
  · intro z hz
    rw [total, opposite_cost hz]
    rfl

end StrictExchange
end
