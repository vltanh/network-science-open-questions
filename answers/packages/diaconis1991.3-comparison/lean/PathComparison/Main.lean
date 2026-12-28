module

public import PathComparison.Paired

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathComparison

/-- Bound a row with a prescribed set of possible off-diagonal terms in `lem:sparse`. -/
theorem sparseRow {F : Type} [Fintype F] (a : F → ℝ) (e : F) (s : Finset F)
    (ha : a e ≤ 1) (hs : e ∉ s) (hb : ∀ f ∈ s, a f ≤ 1/2)
    (hz : ∀ f, f ≠ e → f ∉ s → a f = 0) :
    ∑ f, a f ≤ 1 + (s.card:ℝ)/2 := by
  have hsub : (insert e s) ⊆ (univ : Finset F) := subset_univ _
  rw [← sum_subset hsub (by
    intro g _ h
    simp only [mem_insert, not_or] at h
    exact hz _ h.1 h.2), sum_insert hs]
  have h := sum_le_sum hb
  simp only [sum_const, nsmul_eq_mul] at h
  linarith

/-- Bound a row by a bulk estimate with exceptional columns in `lem:dense`. -/
theorem denseRow {F : Type} [Fintype F] (a : F → ℝ) (s : Finset F) (c : ℝ)
    (hs : ∀ f ∈ s, a f ≤ 1) (hb : ∀ f ∈ sᶜ, a f ≤ c/4) :
    ∑ f, a f ≤ s.card + ((Fintype.card F:ℝ) - s.card) * (c/4) := by
  rw [← sum_add_sum_compl s]
  have lo := sum_le_sum hs
  have hi := sum_le_sum hb
  simp only [sum_const, nsmul_eq_mul, mul_one] at lo hi
  have hcard : (sᶜ.card : ℝ) = Fintype.card F - (s.card:ℝ) := by
    rw [card_compl, Nat.cast_sub (card_le_univ s)]
  rw [hcard] at hi
  exact add_le_add lo hi

end PathComparison
