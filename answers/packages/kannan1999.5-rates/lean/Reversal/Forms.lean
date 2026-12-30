module

public import Reversal.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Reversal


open scoped BigOperators

/-- On a local square, the alternating contrast accounts for the energy lost by taking diagonals. See `lem:diagonal`. -/
theorem diagonal (a b c d : ℝ) :
    (a-c)^2+(b-d)^2+(a-b+c-d)^2 = (a-b)^2+(b-c)^2+(c-d)^2+(d-a)^2 := by
  ring

/-- Comparison of normalized gaps and a strict test including all directions. See `thm:rates`. -/
theorem compareRates {X : Type} (A B : X → ℝ) (a b C D r W : ℝ)
    (cp : 0 < C) (dn : 0 ≤ D) (rn : 0 ≤ r)
    (base : bottom A a) (mixed : bottom (fun x => A x + r*B x) b)
    (forms : ∀ x, 0 ≤ B x ∧ B x ≤ W*A x)
    (parity : ∃ x, A x = 2*C ∧ B x = 0) :
    gap a (C+r*D) ≤ gap b (C+r*D) ∧
    gap b (C+r*D) ≤ gap (min ((1+r*W)*a) (2*C)) (C+r*D) ∧
    (gap a C < gap b (C+r*D) ↔
      ∀ x, r*(D*a-C*B x) < C*(A x-a)) := by
  have hb : 0 < C+r*D := add_pos_of_pos_of_nonneg cp (mul_nonneg rn dn)
  have hp : 0 < 2*(C+r*D) := by positivity
  obtain ⟨i, hi⟩ := base.2
  obtain ⟨j, hj⟩ := mixed.2
  obtain ⟨k, hk, hk'⟩ := parity
  dsimp only at hj
  have lo : a ≤ b := hj ▸ (base.1 j).trans (le_add_of_nonneg_right (mul_nonneg rn (forms j).1))
  have hi₁ : b ≤ (1+r*W)*a := by
    refine (mixed.1 i).trans ?_
    dsimp only
    calc
      _ ≤ A i+r*(W*A i) := by gcongr;exact (forms i).2
      _ = _ := by rw [hi];ring
  have hi₂ : b ≤ 2*C := by simpa [hk,hk'] using mixed.1 k
  unfold gap
  refine ⟨div_le_div_of_nonneg_right lo hp.le,
    div_le_div_of_nonneg_right (le_min hi₁ hi₂) hp.le, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) hp]
  constructor
  · intro h x
    have w := mixed.1 x
    dsimp only at w
    linarith only [h,mul_le_mul_of_nonneg_right w cp.le]
  · intro h
    linarith only [h j,congrArg (fun z => z * C) hj]

end Reversal
