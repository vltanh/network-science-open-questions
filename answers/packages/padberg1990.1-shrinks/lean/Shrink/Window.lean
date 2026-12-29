module

public import Shrink.Flow

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Shrink

variable {V : Type} [Fintype V]

/-- Forced calls and exclusions bracket the total flow count. See `lem:window`. -/
theorem locate (n lo hi : ℕ) (F : Finset ℕ)
    (hf : F ⊆ range n)
    (hs : ∀ t < lo, t ∈ F) (he : ∀ t < n, hi ≤ t → t ∉ F) :
    lo ≤ F.card ∧ F.card ≤ hi := by
  have hs1 : range lo ⊆ F := fun i hi => hs i (mem_range.mp hi)
  have hs2 : F ⊆ range hi := by
    intro i hi'
    exact mem_range.mpr (lt_of_not_ge fun g => he i (mem_range.mp (hf hi')) g hi')
  simpa only [card_range] using And.intro (card_le_card hs1) (card_le_card hs2)

/-- Exceptional cases contribute at most their mass times the worst bound. See `lem:average`. -/
theorem envelope (I : Type) [Fintype I] (p x : I → ℝ) (G : Finset I)
    (a b M : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hg : ∀ i ∈ G, a ≤ x i ∧ x i ≤ b) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ M) :
    (∑ i ∈ G, p i) * a ≤ (∑ i, p i * x i) ∧
    (∑ i, p i * x i) ≤ (∑ i ∈ G, p i) * b + (∑ i ∈ Gᶜ, p i) * M := by
  rw [← sum_add_sum_compl G (fun i => p i * x i), sum_mul, sum_mul, sum_mul]
  constructor
  · apply le_add_of_le_of_nonneg
    · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi).1 (hp i)
    · exact sum_nonneg fun i _ => mul_nonneg (hp i) (hx i).1
  · exact add_le_add
      (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi).2 (hp i))
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (hp i))

end Shrink
