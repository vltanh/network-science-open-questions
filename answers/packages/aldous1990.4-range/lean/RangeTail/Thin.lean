module

public import RangeTail.Profile

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

variable {V : Type} [Fintype V]

private lemma pick (a b q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    (1-q)*a+q*b ≤ a ∨ (1-q)*a+q*b ≤ b := by
  rcases le_total b a with h|h
  · exact .inl (by nlinarith)
  · exact .inr (by nlinarith)

/-- A subset realizes at least the mean penalized score under independent thinning. See `lem:thin`. -/
theorem thinning {V : Type} [Fintype V] (f : ℕ → V → ℝ) (M : V → ℝ)
    (s : Finset ℕ) (q c : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    ∃ u ⊆ s, score M (mixed q f s) - c * q * s.card ≤
      score M (fun v => ∏ i ∈ u, f i v) - c * u.card := by
  induction s using Finset.induction_on generalizing M with
  | empty => exact ⟨∅, Subset.rfl, by simp [score, mixed]⟩
  | @insert i s hi ih =>
    let N (v : V) := f i v * M v
    have eq : score M (mixed q f (insert i s)) - c * q * (insert i s).card =
        (1-q) * (score M (mixed q f s) - c * q * s.card) +
        q * (score N (mixed q f s) - c * q * s.card - c) := by
      have he : score M (mixed q f (insert i s)) =
          (1-q) * score M (mixed q f s) + q * score N (mixed q f s) := by
        unfold score
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro v _
        simp only [mixed, N, prod_insert hi]
        ring
      rw [he, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      ring
    rw [eq]
    rcases pick (score M (mixed q f s) - c * q * s.card)
        (score N (mixed q f s) - c * q * s.card - c) q hq hu with h|h
    · obtain ⟨u, hu, he⟩ := ih M
      exact ⟨u, hu.trans (subset_insert _ _), h.trans he⟩
    · obtain ⟨u, hu, he⟩ := ih N
      refine ⟨insert i u, insert_subset_insert i hu, h.trans ?_⟩
      have hiu : i ∉ u := fun e => hi (hu e)
      have hf : score M (fun v => ∏ j ∈ insert i u, f j v) =
          score N (fun v => ∏ j ∈ u, f j v) := by
        apply sum_congr rfl
        intro v _
        simp only [N, prod_insert hiu]
        ring
      rw [hf, card_insert_of_notMem hiu, Nat.cast_add, Nat.cast_one]
      linarith only [he]

end RangeTail
