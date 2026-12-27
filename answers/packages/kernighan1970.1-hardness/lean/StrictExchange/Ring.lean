module

public import StrictExchange.Whole

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {P B : Type} [Fintype P]

/-- The grid has one ordered axis for each of the cycle directions. -/
def rankSlot (P : Type) [Fintype P] := Fintype.equivFin (Slot P)

def shift (P : Type) [Fintype P] : Equiv.Perm (Slot P) :=
  ((rankSlot P).trans (advance _)).trans (rankSlot P).symm

theorem rank_shift (i : Slot P) : rankSlot P (shift P i) = advance _ (rankSlot P i) :=
  (rankSlot P).apply_symm_apply _

theorem side_card (P : Type) [Fintype P] :
    Fintype.card (Slot P) = 10 * (Fintype.card P + 1) := by
  simp [Slot, Nat.mul_comm]

theorem advance_twice {k : ℕ} (large : 3 ≤ k) (i : Fin k) :
    advance k (advance k i) ≠ i := by
  intro h
  have eq := congrArg Fin.val h
  simp only [advance_val] at eq
  split_ifs at eq <;> omega

theorem shift_ne (i : Slot P) : shift P i ≠ i := by
  intro h
  have e := congrArg (rankSlot P) h
  rw [rank_shift] at e
  exact advance_ne (by rw [side_card]; omega) _ e

theorem shift_distinct (i : Slot P) : shift P i ≠ (shift P).symm i := by
  intro h
  have eq : shift P (shift P i) = i := (congrArg (shift P) h).trans ((shift P).apply_symm_apply i)
  have e := congrArg (rankSlot P) eq
  rw [rank_shift, rank_shift] at e
  exact advance_twice (by rw [side_card]; omega) _ e

theorem shift_all {D : Slot P → Prop} (step : ∀ i, D i → D (shift P i))
    (i : Slot P) (hi : D i) (j : Slot P) : D j := by
  have rule (x : Fin (Fintype.card (Slot P))) (hx : D ((rankSlot P).symm x)) :
      D ((rankSlot P).symm (advance _ x)) := by
    have eq : shift P ((rankSlot P).symm x) = (rankSlot P).symm (advance _ x) := by
      apply (rankSlot P).injective
      simp [rank_shift]
    exact eq ▸ step _ hx
  simpa using cycle_all (P := fun x => D ((rankSlot P).symm x)) rule
    (rankSlot P i) (by simpa) (rankSlot P j)

def oddSlot (i : Slot P) : Bool := decide ((rankSlot P i).val % 2 = 1)

theorem alternate (i : Slot P) : oddSlot (shift P i) ≠ oddSlot i := by
  unfold oddSlot
  rw [rank_shift, advance_val]
  have := side_card P
  have bd := (rankSlot P i).isLt
  rw [ne_eq, decide_eq_decide]
  split <;> omega

def varies (f : Slot P → B) : Prop := ∃ i j, f i ≠ f j

theorem transition (f : Slot P → B) (mix : varies f) :
    ∃ i, f i ≠ f (shift P i) := by
  by_contra! all
  obtain ⟨i,j,e⟩ := mix
  exact e (shift_all (D := fun j => f i = f j) (fun t eq => eq.trans (all t)) i rfl j)

/-- A nonconstant row or column has at least two cut edges on its
    cycle. See `lem:transition`. -/
theorem cycle_cost (f : Slot P → B) :
    2 * bit (varies f) ≤ ∑ i, bit (f i ≠ f (shift P i)) := by
  by_cases mix : varies f
  · obtain ⟨a,diff⟩ := transition f mix
    have lower (i : Slot P) (_ : i ∈ univ) :
        2 * bit (i = a) + bit (f (shift P i) = f a) - bit (f i = f a) ≤
        bit (f i ≠ f (shift P i)) := by
      by_cases eq : i = a
      · subst i; simp [bit, diff, Ne.symm diff]
      rw [bit_no eq, mul_zero, zero_add, sub_le_iff_le_add, add_comm, bit_swap _ (f a), bit_swap (f i) (f a)]
      exact bit_tri _ _ _
    have s := sum_le_sum lower
    have eq := Equiv.sum_comp (shift P) (fun i => bit (f i = f a))
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, bit_one, eq, add_sub_cancel_right] at s
    rw [bit_yes mix]
    exact s
  · rw [bit_no mix, mul_zero]
    exact sum_nonneg fun _ _ => bit_nn _

end StrictExchange
end
