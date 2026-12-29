module

public import Triples.Extension

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {V : Type} [Fintype V]

/-- The extension of each input solution is unique for injective coordinates. See `thm:bijection`. -/
theorem bijection (I D : Type) [Fintype I] [Fintype D]
    (a : I → ℤ) (B T : ℤ) (z : D → ℤ) (hi : Function.Injective z) :
    Set.BijOn (extend (D := D)) {R | Solution a B R}
      {S | Solution (value a B T z) (3*T) S} := by
  have canon (S : Item I D → Item I D → Prop) (hs : Solution (value a B T z) (3*T) S) :
      extend (restrictToInput S) = S := by
    have hz : ∑ u : Item I D, charge z u = 0 := by
      simp only [Fintype.sum_sum_type, charge, sum_const_zero, ← mul_sum]
      ring
    have rows := zeroRows _ _ _ _ _ hs hz (localCharge I D a B T z)
    have mates (i : D) (u : Item I D) :
        S (first i) u ↔ u = first i ∨ u = second i ∨ u = third i := by
      obtain ⟨v,w,h₁,h₂,h₃,he,h⟩ := hs.2 (first i)
      have hq := rows (first i)
      rw [rowSum _ h₁ h₂ h₃ h] at hq
      rcases aligned I D a B T z hi i v w he hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h u
      · rw [h, @or_comm (u = third i) (u = second i)]
    have dummy (i : D) (u : Item I D) :
        extend (restrictToInput S) (first i) u ↔ S (first i) u := by
      rw [mates]
      rcases u with x|x|x|x <;> simp [extend, first, second, third, key, eq_comm]
    funext x y
    apply propext
    rcases x with x|i|i|i
    · cases y with
      | inl y => exact Iff.rfl
      | inr j => exact iff_of_false id ((restriction I D a B T z S hs).2 x j)
    · exact dummy i y
    · have e := hs.1 (first i) (second i) ((mates _ _).mpr (Or.inr (Or.inl rfl)))
      change _ ↔ S (second i) y
      rw [e]
      have h := dummy i y
      cases y <;> exact h
    · have e := hs.1 (first i) (third i) ((mates _ _).mpr (Or.inr (Or.inr rfl)))
      change _ ↔ S (third i) y
      rw [e]
      have h := dummy i y
      cases y <;> exact h
  refine ⟨fun R hr => extension I D a B T z R hr, ?_, ?_⟩
  · intro R _ R' _ he
    exact congrArg restrictToInput he
  · intro S hs
    exact ⟨restrictToInput S, (restriction I D a B T z S hs).1, canon S hs⟩

end Triples
