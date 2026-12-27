module

public import StrictExchange.Defect

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

theorem expand_degree (S : Finset V) :
    ∑ v, ∑ w, bit (R.H.Adj v w) * bit (v ∈ S) = R.volume S := by
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul, sum_bits, mul_comm]
  rfl

theorem volume_twice (S : Finset V) :
    ∑ v, ∑ w, bit (R.H.Adj v w) * (bit (v ∈ S) + bit (w ∈ S)) = 2 * R.volume S := by
  simp only [mul_add, sum_add_distrib, R.expand_degree, two_mul]
  congr 1
  rw [sum_comm, ← R.expand_degree]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rw [show R.H.Adj w v ↔ R.H.Adj v w from ⟨fun e => e.symm, fun e => e.symm⟩]

theorem boundary_step {B : Type} (i j b : B) :
    bit (i = b) + bit (j = b) ≤ bit (i ≠ j) + 2 * (bit (i = b) * bit (j = b)) := by
  by_cases first : i = b
  · subst i
    by_cases second : j = b <;> simp [second, Ne.symm, bit]
  by_cases second : j = b
  · subst j
    simp [first, bit]
  · simpa [first, second] using bit_nn (i ≠ j)

theorem boundary_exact {B : Type} {i j a b : B} (ne : b ≠ a)
    (one : i = a ∨ i = b) (two : j = a ∨ j = b) :
    bit (i = b) + bit (j = b) = bit (i ≠ j) + 2 * (bit (i = b) * bit (j = b)) := by
  rcases one with rfl|rfl <;> rcases two with rfl|rfl <;> simp [ne, Ne.symm ne, bit]

theorem charge (S : Finset V) (y : Plan V k) :
    R.loss y + 2 * R.inside S = ∑ v, ∑ w, bit (R.H.Adj v w) *
      (bit (y (inl (R.root,v)) ≠ y (inl (R.root,w))) + 2 * (bit (v ∈ S) * bit (w ∈ S))) := by
  simp only [loss, inside, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring

/-- Every edge leaving the selected set is lost. See `lem:boundary`. -/
theorem boundary (y : Plan V k) :
    2 * R.volume (R.selected y) ≤ R.loss y + 2 * R.inside (R.selected y) := by
  rw [← R.volume_twice, R.charge]
  refine sum_le_sum fun v _ => sum_le_sum fun w _ => bit_times _ ?_
  simp only [R.selected_iff]
  exact boundary_step _ _ _

theorem boundary_tight (zero : R.errors y = 0) :
    2 * R.volume (R.selected y) = R.loss y + 2 * R.inside (R.selected y) := by
  have two (v : V) : y (inl (R.root,v)) = R.root ∨ y (inl (R.root,v)) = R.second :=
    (R.clean zero (R.root,v)).imp_right (fun e => e.2)
  rw [← R.volume_twice, R.charge]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  simp only [R.selected_iff]
  rw [boundary_exact R.second_ne (two v) (two w)]

end Design

end StrictExchange
end
