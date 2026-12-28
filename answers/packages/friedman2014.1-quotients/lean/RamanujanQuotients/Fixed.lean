module

public import RamanujanQuotients.Cover

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RamanujanQuotients

/-- A side-changing word closes downstairs exactly at a solution of the conjugacy equation. See `thm:closure`. -/
theorem closure {G I : Type} [Group G] (D : Fold G I) (w : List I)
    (ho : ∀ x, D.side (x * value D w) = !(D.side x)) (x : G) :
    walk D (project D x) w = project D x ↔ x * value D w = D.h * x := by
  rw [endpoint]
  constructor
  · intro e
    have t := (pair D).1 (x * value D w)
    rw [ho, e] at t
    have u := (pair D).1 x
    cases k : D.side x <;> simp [decode, k] at t u
    · rw [← t, u]
    · have v := congrArg (D.h * ·) u
      rw [← mul_assoc, D.hh, one_mul] at v
      exact t.symm.trans v
  · intro e
    rw [e]
    let y := project D x
    have t : D.h * x = decode D y (!(D.side x)) := by
      have u : decode D y (D.side x) = x := (pair D).1 x
      cases k : D.side x <;> simp [decode, k] at u ⊢
      · rw [u]
      · rw [← u, ← mul_assoc, D.hh, one_mul]
    rw [t, ((pair D).2 _ _).1]

/-- Each closing side-changing word has half the centralizer size in roots. See `thm:count`. -/
theorem fixedCount {G I : Type} [Group G] [Fintype G] (D : Fold G I) (w : List I)
    (ho : ∀ x, D.side (x * value D w) = !(D.side x))
    (x : G) (hx : x * value D w = D.h * x) :
    2 * Fintype.card (roots D w) = Fintype.card (commuting D) := by
  let e : solutions D w ≃ roots D w × Bool :=
    { toFun := fun y => (⟨project D y.1, (closure D w ho y.1).2 y.2⟩, D.side y.1)
      invFun := fun u => ⟨decode D u.1.1 u.2, by
        apply (closure D w ho _).1
        rw [((pair D).2 _ _).1]
        exact u.1.2⟩
      left_inv := fun y => Subtype.ext ((pair D).1 y.1)
      right_inv := fun u => Prod.ext (Subtype.ext ((pair D).2 _ _).1) ((pair D).2 _ _).2 }
  have hy : x⁻¹ * D.h = value D w * x⁻¹ := by
    apply mul_left_cancel (a := x)
    rw [← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, hx, mul_assoc, mul_inv_cancel, mul_one]
  let t : solutions D w ≃ commuting D :=
    { toFun := fun y => ⟨y.1 * x⁻¹, by
        rw [mul_assoc, hy, ← mul_assoc, y.2, mul_assoc]⟩
      invFun := fun u => ⟨u.1 * x, by
        rw [mul_assoc, hx, ← mul_assoc, u.2, mul_assoc]⟩
      left_inv := fun y => Subtype.ext (inv_mul_cancel_right y.1 x)
      right_inv := fun u => Subtype.ext (mul_inv_cancel_right u.1 x) }
  have hz := Fintype.card_congr (e.symm.trans t)
  rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm] at hz
  exact hz

end RamanujanQuotients
