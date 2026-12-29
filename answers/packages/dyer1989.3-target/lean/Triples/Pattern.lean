module

public import Triples.Charge

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Triples

variable {V : Type} [Fintype V]

private lemma midpoint (x y t : ℤ) (h : x+y=2*t) :
    0 ≤ x^2 + y^2 + -2*t^2 ∧
    (x^2 + y^2 + -2*t^2 = 0 → x = t ∧ y = t) := by
  have e : x = 2*t-y := by omega
  rw [e]
  have id : (2*t-y)^2 + y^2 + -2*t^2 = 2*(y-t)^2 := by ring
  rw [id]
  refine ⟨by nlinarith [sq_nonneg (y-t)], fun h₁ => ?_⟩
  have hy : y - t = 0 := by
    apply sq_eq_zero_iff.mp
    omega
  omega

set_option maxHeartbeats 1800000 in
/-- Nonnegative charge of a target triple. See `lem:charge`. -/
theorem localCharge (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (u v w : Item I D)
    (he : value a B T z u + value a B T z v + value a B T z w = 3*T) :
    0 ≤ charge z u + charge z v + charge z w := by
  rcases u with i|i|i|i <;> rcases v with j|j|j|j <;> rcases w with k|k|k|k <;>
    simp only [value, charge] at he ⊢ <;> try omega
  all_goals
    first
    | linarith [(midpoint (z i) (z j) (z k) (by omega)).1]
    | linarith [(midpoint (z i) (z k) (z j) (by omega)).1]
    | linarith [(midpoint (z j) (z k) (z i) (by omega)).1]

/-- A zero-charge triple containing a first item uses matching indices. See `lem:aligned`. -/
theorem aligned (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (hi : Function.Injective z) (i : D) (v w : Item I D)
    (he : value a B T z (first i) + value a B T z v + value a B T z w = 3*T)
    (hz : charge (I := I) z (first i) + charge z v + charge z w = 0) :
    (v = second i ∧ w = third i) ∨ (v = third i ∧ w = second i) := by
  rcases v with j|j|j|j <;> rcases w with k|k|k|k <;>
    simp [value, charge, second, third] at he hz ⊢ <;> try omega
  · obtain ⟨e,g⟩ := (midpoint (z i) (z j) (z k) (by omega)).2 (by linarith)
    exact ⟨hi (g.trans e.symm),hi e.symm⟩
  · obtain ⟨e,g⟩ := (midpoint (z i) (z k) (z j) (by omega)).2 (by linarith)
    exact ⟨hi e.symm,hi (g.trans e.symm)⟩

end Triples
