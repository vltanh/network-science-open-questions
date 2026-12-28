module

public import DyadScore.Score

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DyadScore

variable {V : Type} [Fintype V]

/-- Subtracting a common part contracts the oscillation. See `lem:overlap`. -/
theorem overlap {V : Type} [Fintype V] (u v c f : V → ℝ) (a b δ : ℝ)
    (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1) (hc : ∑ i, c i = δ)
    (h₁ : ∀ i, c i ≤ u i) (h₂ : ∀ i, c i ≤ v i)
    (ha : ∀ i, a ≤ f i) (hb : ∀ i, f i ≤ b) :
    dot u f - dot v f ≤ (1-δ)*(b-a) := by
  unfold dot
  calc
    _ ≤ ∑ i, ((u i - c i)*b - (v i - c i)*a) := by
      rw [← sum_sub_distrib]
      exact sum_le_sum fun i _ => by
        linarith [mul_le_mul_of_nonneg_left (hb i) (sub_nonneg.mpr (h₁ i)),
          mul_le_mul_of_nonneg_left (ha i) (sub_nonneg.mpr (h₂ i))]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, sum_sub_distrib, hu, hv, hc]
      ring

/-- The coupled sender and receiver equations have bounded oscillations. See `lem:oscillations`. -/
theorem oscillations (A B M δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 1)
    (hA : A ≤ 2*M + (1-δ)*B) (hB : B ≤ 2*M + (1-δ)*A) :
    A ≤ 2*M/δ ∧ B ≤ 2*M/δ := by
  rcases le_total A B with h | h
  · have h' : B ≤ 2*M/δ := by
      rw [le_div_iff₀ hd]
      linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]
    exact ⟨h.trans h', h'⟩
  · have h' : A ≤ 2*M/δ := by
      rw [le_div_iff₀ hd]
      linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]
    exact ⟨h', h.trans h'⟩

end DyadScore
