module

public import IsomerDelay.Delay
public import IsomerDelay.Greedy
public import IsomerDelay.Atlas

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable [DecidableEq V]

private def hold (D : Finset V) (p : Equiv.Perm V) (x : V) :=
  if x ∈ D then x else p x

private theorem cancel_hold (D : Finset V) (p : Equiv.Perm V)
    (carry : ∀ x, p x ∈ D ↔ x ∈ D) :
    Function.LeftInverse (hold D p.symm) (hold D p) := by
  intro x
  by_cases h : x ∈ D
  · simp [hold, h]
  · simp [hold, h, carry]

/-- An isomorphism on the residual graph respecting the ordered interface
can be made the identity on the exhausted part before adjoining the fixed edges. -/
theorem lift_marked {C : Type*} (colour : V → C) (P : Graph V)
    (D I : Finset V) (p : Equiv.Perm V)
    (colour_ok : ∀ x, colour (p x) = colour x)
    (iso : ∀ x y, Y (p x) (p y) = X x y)
    (carry : ∀ x, p x ∈ D ↔ x ∈ D)
    (marked : ∀ x ∈ I, p x = x)
    (inactive : ∀ x y, x ∈ D ∨ y ∈ D → Y x y = 0)
    (support : ∀ x y, 0 < P x y → x ∈ D ∪ I ∧ y ∈ D ∪ I) :
    ∃ q : Equiv.Perm V, (∀ x, colour (q x) = colour x) ∧
      (∀ x ∈ D ∪ I, q x = x) ∧ ∀ x y, (P+Y) (q x) (q y) = (P+X) x y := by
  have reverse (x : V) : p.symm x ∈ D ↔ x ∈ D := by
    simpa using (carry (p.symm x)).symm
  let q : Equiv.Perm V := ⟨hold D p, hold D p.symm, cancel_hold D p carry,
    cancel_hold D p.symm reverse⟩
  have rule (x : V) : q x = if x ∈ D then x else p x := rfl
  have fixed (x : V) (hx : x ∈ D ∪ I) : q x = x := by
    rw [rule]
    rcases mem_union.mp hx with h | h
    · simp [h]
    · simp [marked _ h]
  refine ⟨q, fun x => by rw [rule]; split <;> simp [colour_ok], fixed, ?_⟩
  intro x y
  have pres : P (q x) (q y) = P x y := by
    by_cases hy : 0 < P x y
    · rw [fixed _ (support _ _ hy).1, fixed _ (support _ _ hy).2]
    by_cases hx : 0 < P (q x) (q y)
    · have eqx := q.injective (fixed _ (support _ _ hx).1)
      have eqy := q.injective (fixed _ (support _ _ hx).2)
      rw [eqx, eqy]
    omega
  simp only [Pi.add_apply, pres, ← iso x y]
  rw [rule x, rule y]
  by_cases hx : x ∈ D
  · rw [ite_eq_left hx, inactive _ _ (.inl hx), inactive _ _ (.inl ((carry x).mpr hx))]
  rw [ite_eq_right hx]
  split
  · rename_i hy
    rw [inactive _ _ (.inr hy), inactive _ _ (.inr ((carry y).mpr hy))]
  rfl

end IsomerDelay
