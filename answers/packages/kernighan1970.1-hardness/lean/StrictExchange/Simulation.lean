module

public import StrictExchange.Incidence

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X P B : Type} {π : Equiv.Perm (X × P)}

variable [Fintype P]

variable [Fintype X]

theorem charged_links (π : Equiv.Perm (X × P)) (y : Fiber X P → B) :
    ∑ a : Cell X P, bit (terminal a.2.1 a.2.2) *
      bit (y (tile a false) ≠ y (tile (wiring π a) true)) = links π y := by
  have term : univ.filter (fun a : Cell X P => terminal a.2.1 a.2.2) = univ.image atPort := by
    apply Finset.ext
    intro a
    rw [mem_filter, mem_image]
    simp only [mem_univ, true_and]
    rcases cell_cases a with out|⟨t,rfl⟩
    · exact iff_of_false out (by rintro ⟨t,rfl⟩; exact out ⟨t.2,rfl⟩)
    · exact iff_of_true ⟨t.2,rfl⟩ ⟨t,rfl⟩
  simp only [bit_mul]
  rw [← sum_filter, term, sum_image atPort_inj.injOn]
  refine sum_congr rfl fun a _ => ?_
  change bit (_ ≠ y (tile (redirect π (atPort a)) true)) = _
  rw [redirect_at]
  rfl

theorem split_rungs (π : Equiv.Perm (X × P)) (y : Fiber X P → B) :
    rungsCost π y = links π y +
      ∑ u, rung (horizontal (piece y u)) (vertical (piece y u)) := by
  rw [← charged_links π y]
  have eq : ∑ a : Cell X P, bit (¬terminal a.2.1 a.2.2) *
      bit (y (tile a false) ≠ y (tile a true)) =
      ∑ u, rung (horizontal (piece y u)) (vertical (piece y u)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [← eq, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases t : terminal a.2.1 a.2.2
  · simp [t]
  · have h : wiring π a = a := redirect_other _ t
    simp [t, h]

/-- The ordered cost counts the two orientations of each cycle edge,
    intact rung and rewired contact. See `lem:lift-cost`. -/
theorem lift_cost (π : Equiv.Perm (X × P)) (y : Fiber X P → B) :
    cost (liftGraph π) y = 2 * (links π y + inside y) := by
  unfold cost
  simp only [incident, sum_add_distrib]
  rw [twin_sum, backward_sum, forward_sum, split_rungs, inside]
  simp only [inner, sum_add_distrib]
  ring

theorem lift_whole (π : Equiv.Perm (X × P)) (z : X → B) :
    cost (liftGraph π) (whole P z) = 2 * wireCost π z := by
  rw [lift_cost]
  have zero : inside (whole P z) = 0 := by
    simp [inside, inner, along, rung, gap, horizontal, vertical, piece, whole]
  rw [zero, add_zero]
  rfl

/-- The grid simulates every contact permutation with exact whole
    cost and a support-preserving improvement for split assignments.
    See `thm:simulation`. -/
theorem simulate (π : Equiv.Perm (X × P)) :
    ∃ L : SimpleGraph (Fiber X P), Simulation π L := by
  refine ⟨liftGraph π, cubic_lift π, group_joined π, ?_, matching_lift π, lift_whole π, ?_⟩
  · exact fun a => ⟨_,_,contact π a⟩
  · intro B _ n y bal mixed
    obtain ⟨z,h,s,le⟩ := rounded π bal mixed
    refine ⟨z,h,s,?_⟩
    rw [lift_cost]
    omega

end StrictExchange
end
