module

public import StrictExchange.Tally

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k : ℕ} {y : Plan V k}

def entering {X B : Type} [Fintype X] (x y : X → B) (i : B) : ℤ :=
  ∑ u, bit (x u ≠ i ∧ y u = i)

theorem traffic {X B : Type} [Fintype X] {x y : X → B} {n : ℕ}
    (old : Balanced x n) (new : Balanced y n) (i : B) : entering x y i = lost x y i i := by
  have diff : entering x y i - lost x y i i = load y i - load x i := by
    simp only [entering, lost, load, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [bit_and, bit_ne, bit_ne]
    ring
  rw [old i, new i, sub_self] at diff
  exact sub_eq_zero.mp diff

theorem lost_parts (y : Plan V k) (i j : Fin k) : lost home y i j =
    (∑ v : V, bit (y (inl (i,v)) ≠ j)) + (∑ a : Index V, bit (y (inr (i,a)) ≠ j)) := by
  simp only [lost, Fintype.sum_sum_type, Fintype.sum_prod_type, home_left, home_right, ← mul_sum]
  rw [sum_eq_single i, sum_eq_single i]
  · simp
  all_goals first | intro b _ ne; simp [ne] | simp

namespace Design

variable {h : ℕ} (R : Design V k h)

theorem selected_arrive (y : Plan V k) :
    (#(R.selected y) : ℤ) ≤ entering home y R.second := by
  rw [entering, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => bit_nn _))
  refine le_trans ?_ (single_le_sum (f := fun i => ∑ v : V, bit
    (home (inl (i,v)) ≠ R.second ∧ y (inl (i,v)) = R.second)) (fun _ _ =>
    sum_nonneg fun _ _ => bit_nn _) (mem_univ R.root))
  rw [← count_mem]
  simp [Ne.symm R.second_ne]

theorem mover_departures (y : Plan V k) (i : Fin k) :
    (∑ v : V, bit (y (inl (i,v)) ≠ i)) ≤ R.tally y i + R.errors y := by
  rw [errors, Fintype.sum_prod_type]
  refine le_trans ?_ (add_le_add_right (single_le_sum
    (f := fun j => ∑ v, bit (R.bad y (j,v))) (fun _ _ => sum_nonneg fun _ _ => bit_nn _)
    (mem_univ i)) _)
  rw [tally, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases e : R.going y (i,v)
  · rw [bit_yes e]
    exact (bit_le _).trans (le_add_of_nonneg_right (bit_nn _))
  · by_cases back : y (inl (i,v)) = i <;> simp [bad, e, bit, back]

theorem anchor_departures (y : Plan V k) (i : Fin k) :
    ∑ a : Index V, bit (y (inr (i,a)) ≠ i) ≤ dropped y := by
  rw [dropped, Fintype.sum_prod_type]
  exact single_le_sum (f := fun j => ∑ a, bit (misplaced y (j,a)))
    (fun _ _ => sum_nonneg fun _ _ => bit_nn _) (mem_univ i)

/-- Each arrival from the root needs a vacancy. See `lem:capacity`. -/
theorem capacity (bal : Balanced y (16 * size V)) :
    (#(R.selected y) : ℤ) ≤ h + R.errors y + dropped y := by
  have inc := R.selected_arrive y
  rw [traffic home_balanced bal, lost_parts] at inc
  exact inc.trans (add_le_add ((R.mover_departures y _).trans
    (add_le_add_left (R.tally_le y R.second_ne) _)) (anchor_departures y _))

end Design

end StrictExchange
end
