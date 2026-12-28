module

public import TreeDegrees.Clique
public import TreeDegrees.Compare
public import TreeDegrees.Poisson

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace TreeDegrees

/-- A rootwise quantitative form of Aldous's Conjecture 13. See `thm:aldous`. -/
theorem aldous (a b : ℕ) (G : Network a b) (ht : 0 < (trees G).eval 1)
    (hdeg : ∀ i : Neighbors a, ∑ j, G.w (Sum.inl i) j ≤ a) (k : ℕ) :
    cdf (trees G) (k + 1) ≤ Real.exp (2 / (a + 2)) * poisson k := by
  have hs : budget G ≤ (a : ℝ) * (a + 1 : ℝ) := by
    unfold budget
    calc
      _ ≤ ∑ _ : Neighbors a, (a : ℝ) := sum_le_sum fun i _ => hdeg i
      _ = _ := by simp [Neighbors, mul_comm]
  exact (dominance a b G (a + 1) ht (by positivity) hs k).trans (binomialTail a k)

end TreeDegrees
