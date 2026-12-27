module

public import StrictExchange.Flow

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

theorem pick_ready (S : Finset V) {i : Fin k} {v : V} (e : v ∈ R.pick S i) :
    R.eligible (i,v) := by
  by_cases root : i = R.root
  · exact .inl root
  · exact .inr (by simpa [pick, root] using e)

theorem route_moves (S : Finset V) (i : Fin k) (v : V) :
    R.going (R.route S) (i,v) ↔ v ∈ R.pick S i := by
  rw [going, route]
  split
  next e => exact iff_of_true ⟨R.pick_ready S e, rfl⟩ e
  next e => exact iff_of_false (fun g => advance_ne R.many i g.2.symm) e

theorem route_clean (S : Finset V) : R.errors (R.route S) = 0 := by
  unfold errors
  refine sum_eq_zero fun ⟨i,v⟩ _ => bit_no ?_
  rintro ⟨ne,no⟩
  have out := (R.route_moves S i v).not.mp no
  exact ne (by rw [route, ite_eq_right out])

theorem route_select (S : Finset V) : R.selected (R.route S) = S := by
  ext v
  rw [← R.goes_root, R.route_moves, pick, ite_eq_left rfl]

theorem route_fixed (S : Finset V) : Fixed (R.route S) := fun _ => rfl

theorem route_marked (S : Finset V) : R.bonus (R.route S) = 1 := by
  unfold bonus special
  exact bit_yes ((R.route_moves ..).mpr (by simp [pick, R.second_ne, R.marked]))

theorem route_tally (sz : #S = h) (i : Fin k) : R.tally (R.route S) i = (h : ℤ) := by
  simp only [tally, R.route_moves, count_mem]
  unfold pick
  split <;> simp [sz,R.full]

theorem route_balanced (sz : #S = h) : Balanced (R.route S) (16 * size V) := by
  intro i
  rw [R.load_flow (R.route_fixed S) (R.route_clean S), R.route_tally sz, R.route_tally sz]
  omega

theorem route_loss (sz : #S = h) (i : Fin k) : lost home (R.route S) i i = (h : ℤ) := by
  have expr (v : V) : (R.route S (inl (i,v)) ≠ i) ↔ v ∈ R.pick S i := by
    rw [route]
    split <;> simp_all [advance_ne R.many i]
  rw [lost_parts, ← R.route_tally sz i]
  simp only [expr, tally, R.route_moves]
  simp [route, bit]

/-- Each clique sends exactly h movers along each step of the cycle.
    See `lem:canonical`. -/
theorem realizes (wit : Witness R.H h S) :
    Balanced (R.route S) (16 * size V) ∧
    cost R.graph home - cost R.graph (R.route S) = 2 ∧
    ∀ i, lost home (R.route S) i i = (h : ℤ) := by
  refine ⟨R.route_balanced wit.1, ?_, R.route_loss wit.1⟩
  rw [R.exact_gain (R.route_fixed S) (R.route_clean S), R.route_select, wit.1, R.perfect wit,
    R.route_marked]
  ring

end Design

end StrictExchange
end
