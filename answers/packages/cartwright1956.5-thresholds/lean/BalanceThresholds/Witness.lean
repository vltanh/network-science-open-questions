module

public import BalanceThresholds.Bound
import Mathlib.Tactic.Linarith

@[expose] public section
open Finset

namespace BalanceThresholds

variable {E X : Type} [DecidableEq E]

variable {keep : X → Finset E} {S J : Finset E}

theorem MaxOn.cost_floor (mx : MaxOn keep S J) (x : X) (j : J ⊆ keep x) :
    #(S \ J) ≤ #(S \ keep x) := by
  have := mx.2.2 x j
  exact card_le_card (by grind)

theorem MaxOn.obstruction (mx : MaxOn keep S J) (ne : J ≠ S) (x : X) :
    1 ≤ #(S \ keep x) := by
  have sub := mx.1
  apply card_pos.mpr
  apply sdiff_nonempty.mpr
  intro h
  have hx := mx.2.2 x (sub.trans h)
  exact ne (Subset.antisymm sub (subset_inter (Subset.rfl) h |>.trans hx))

variable [Fintype E] [Nonempty X]

theorem Fits.zero (hf : Fits keep S) : deficit keep S = 0 := by
  obtain ⟨x, hx⟩ := hf
  have := deficit_le keep S x
  rwa [sdiff_eq_empty_iff_subset.mpr hx, card_empty, Nat.le_zero] at this

theorem unit_deficit (mx : MaxOn keep S J) (ne : J ≠ S) {e : E}
    (hf : Fits keep (S.erase e)) : deficit keep S = 1 := by
  obtain ⟨x, hx⟩ := deficit_attained keep S
  obtain ⟨y, hy⟩ := hf
  exact le_antisymm ((deficit_le keep S y).trans (card_le_one.mpr (by grind)))
    (hx ▸ mx.obstruction ne x)

omit [Fintype E] [Nonempty X] in
theorem cost_formula (ne : J ≠ S) (keep : X → Finset E) (r : ℝ) (x : X) :
    loss keep {S,J} (surcharge S r) x =
      #(S \ keep x) + (r - 1) * #(J \ keep x) := by
  simp [loss, surcharge, ne, Ne.symm ne]

/-- The unit witness attains every factor between one and its repair size,
    with that factor as its strength cap. See `thm:sharp`. -/
theorem sharp (mx : MaxOn keep S J) (ne : J ≠ S) {e : E}
    (hf : Fits keep (S.erase e)) {r : ℝ} (hr : 1 ≤ r) (cap : r ≤ #(S \ J)) :
    Nested {S,J} ∧ (∀ T ∈ ({S,J} : Finset (Finset E)), 0 ≤ surcharge S r T) ∧
    (∀ a, strength {S,J} (surcharge S r) a = if a ∈ J then r else if a ∈ S then 1 else 0) ∧
    area keep {S,J} (surcharge S r) = 1 ∧ optimum keep {S,J} (surcharge S r) = r := by
  have sub := mx.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Nested
    grind
  · intro T _
    unfold surcharge
    split <;> linarith
  · intro a
    by_cases aj : a ∈ J
    · simp [strength, surcharge, ne, Ne.symm ne, aj, sub aj]
    · simp [strength, surcharge, Ne.symm ne, aj]
  · simp [area, surcharge, ne, Ne.symm ne, unit_deficit mx ne hf, mx.2.1.zero]
  · apply le_antisymm
    · obtain ⟨x, hx⟩ := hf
      apply (optimum_le _ _ _ x).trans
      rw [cost_formula ne]
      have a : (#(S \ keep x) : ℝ) ≤ 1 := by
        exact_mod_cast (show #(S \ keep x) ≤ 1 from card_le_one.mpr (by grind))
      have b : (#(J \ keep x) : ℝ) ≤ 1 := by
        exact_mod_cast (show #(J \ keep x) ≤ 1 from card_le_one.mpr (by grind))
      linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hr)]
    · obtain ⟨x, hx⟩ := optimum_attained keep {S,J} (surcharge S r)
      rw [← hx, cost_formula ne]
      by_cases j : J ⊆ keep x
      · rw [sdiff_eq_empty_iff_subset.mpr j, card_empty, Nat.cast_zero, mul_zero, add_zero]
        exact cap.trans (Nat.cast_le.mpr (mx.cost_floor x j))
      · have a : (1 : ℝ) ≤ #(S \ keep x) := by exact_mod_cast mx.obstruction ne x
        have b : (1 : ℝ) ≤ #(J \ keep x) := by
          exact_mod_cast (show 1 ≤ #(J \ keep x) from card_pos.mpr (sdiff_nonempty.mpr j))
        linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hr)]

/-- The test by unit repairs is necessary and sufficient for a uniform
    comparison of the two weighted quantities. See `thm:equivalence`. -/
theorem factor_iff {k : ℕ} (hk : 1 ≤ k) :
    (∀ (C : Finset (Finset E)) (w : Finset E → ℝ), Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum keep C w ≤ (k : ℝ) * area keep C w) ↔ Single keep k := by
  refine ⟨fun h S J e mx hf => ?_, fun h _ _ ch hw => (factor_bound hk h ch hw).2⟩
  by_contra! large
  have ne : J ≠ S := by
    rintro rfl
    simp at large
  have one : (1 : ℝ) ≤ #(S \ J) := by exact_mod_cast hk.trans large.le
  obtain ⟨ch, pos, _, ha, ho⟩ := sharp mx ne hf one (le_refl _)
  have bound := h _ _ ch pos
  rw [ha, ho, mul_one] at bound
  exact large.not_ge (Nat.cast_le.mp bound)

end BalanceThresholds
