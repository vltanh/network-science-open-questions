module

public import TreeDegrees.Main

public section
open Finset Polynomial Matrix
open TreeDegrees

namespace TreeDegreesChallenge

theorem matrixTree (a b : ℕ) (G : Network a b) (x : ℝ) :
    (trees G).eval x = (grounded G x).det := by
  exact TreeDegrees.matrixTree a b G x

theorem factors (a b : ℕ) (G : Network a b) (ht : 0 < (trees G).eval 1) :
    ∃ (c : ℝ) (μ : Neighbors a → ℝ) (j : Neighbors a),
      0 < c ∧ (∀ i, 0 ≤ μ i) ∧ μ j = 0 ∧ (∑ i, μ i) ≤ budget G ∧
      trees G = C c * ∏ i, (X + C (μ i)) := by
  exact TreeDegrees.factors a b G ht

theorem smoothing (a : ℕ) (S : Finset (Neighbors a)) (μ : Neighbors a → ℝ)
    (d : ℝ) (hp : ∀ i ∈ S, 0 ≤ μ i) (hd : 0 ≤ d)
    (hsum : ∑ i ∈ S, μ i ≤ S.card * d) (k : ℕ) :
    cdf (∏ i ∈ S, (X + C (μ i))) k ≤ cdf (bin S.card d) k := by
  exact TreeDegrees.smoothing a S μ d hp hd hsum k

theorem dominance (a b : ℕ) (G : Network a b) (d : ℝ)
    (ht : 0 < (trees G).eval 1) (hd : 0 ≤ d) (hsum : budget G ≤ a * d)
    (k : ℕ) : cdf (trees G) (k + 1) ≤ cdf (bin a d) k := by
  exact TreeDegrees.dominance a b G d ht hd hsum k

theorem sharp (a : ℕ) :
    trees (complete a) = X * bin a (a + 1) := by
  exact TreeDegrees.sharp a

theorem binomialTail (a k : ℕ) :
    cdf (bin a (a + 1)) k ≤ Real.exp (2 / (a + 2)) * poisson k := by
  exact TreeDegrees.binomialTail a k

theorem aldous (a b : ℕ) (G : Network a b) (ht : 0 < (trees G).eval 1)
    (hdeg : ∀ i : Neighbors a, ∑ j, G.w (Sum.inl i) j ≤ a) (k : ℕ) :
    cdf (trees G) (k + 1) ≤ Real.exp (2 / (a + 2)) * poisson k := by
  exact TreeDegrees.aldous a b G ht hdeg k

end TreeDegreesChallenge
