module

public import SparseColours.SurplusDefs
public import SparseColours.StatisticDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Small-density failure probabilities for sublinear budgets. -/

@[expose] public section

open Filter Topology
noncomputable section

namespace SparseColours

/-- The competing scales per required monochromatic edge.
The budget u−1 permits u−1 monochromatic edges. -/
def earlyRate (q n u : ℕ) : ℝ :=
  if q = 3 then max (((u:ℝ)/n)^q) (1/((n:ℝ)^2*u)) else ((u:ℝ)/n)^q

/-- Upper bound by induced subgraphs, lower bounds by concentrated edges
and by four-cliques, and the logarithmic rate. -/
structure SparseDeviation : Prop where
  upper (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ u m : ℕ, 1 ≤ u → u ≤ n → 8*m ≤ n →
      failureProb (Fin n) q (u-1) m ≤ (C * earlyRate q n u)^u
  dense (q : ℕ) [NeZero q] (hq : 3 ≤ q) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (c δ : ℝ) (U : ℕ), 0 < c ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u m : ℕ, U ≤ u → (u:ℝ) ≤ δ*n → a*n ≤ m → m ≤ n.choose 2 →
        (c * ((u:ℝ)/n)^((q:ℝ)+ε))^u ≤ failureProb (Fin n) q (u-1) m
  cliques {a : ℝ} (ha : 0 < a) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u m : ℕ, 1 ≤ u → (u:ℝ) ≤ δ*n → a*n ≤ m → m ≤ n.choose 2 →
        (c / ((n:ℝ)^2*u))^u ≤ failureProb (Fin n) 3 (u-1) m
  sharp (q : ℕ) [NeZero q] (hq : 3 ≤ q) {a : ℝ} (ha : 0 < a)
      {u m : ℕ → ℕ} (hu : ∀ᶠ n in atTop, 1 ≤ u n)
      (hsmall : Tendsto (fun n => (u n:ℝ) / n) atTop (𝓝 0))
      (hlarge : q = 3 ∨ Tendsto u atTop atTop)
      (hm : ∀ᶠ n in atTop, a*n ≤ m n ∧ 8*m n ≤ n) :
    Tendsto (fun n =>
      Real.log (failureProb (Fin n) q (u n-1) (m n)) /
        ((u n:ℝ) * Real.log (earlyRate q n (u n)))) atTop (𝓝 1)

end SparseColours
