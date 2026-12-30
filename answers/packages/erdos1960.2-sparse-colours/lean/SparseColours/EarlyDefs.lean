module

public import SparseColours.StatisticDefs

/-! The transition from small dense obstructions to Gaussian upper bounds. -/

@[expose] public section
open Filter
noncomputable section

namespace SparseColours

/-- A Gaussian upper bound through a linear interval before the mean. -/
def GaussianEarly (q : ℕ) [NeZero q] (r : ℕ → ℕ) : Prop :=
  ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, (m:ℝ) ≤ meanAt q n (r n) → meanAt q n (r n) - m ≤ δ*n →
      failureProb (Fin n) q (r n) m ≤ C * Real.exp (-c * (meanAt q n (r n)-m)^2 / n)

/-- A budget-dependent bound, a small-subgraph obstruction and the exact criterion
for a Gaussian bound on the early side. -/
structure EarlyLaw : Prop where
  upper (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, r ≤ R*n → ∀ m : ℕ, (m:ℝ) ≤ meanAt q n r →
        let u := min (r:ℝ) ((meanAt q n r - m) * Real.sqrt r / Real.sqrt n)
        failureProb (Fin n) q r m ≤ C * Real.exp (-c * u^2 / n)
  obstruction (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r m : ℕ, C*(r+1) ≤ m → m ≤ n.choose 2 →
      C*(r+1) ≤ n → (((r:ℝ)+1)/n)^(C*(r+1)) ≤ failureProb (Fin n) q r m
  positive_budget (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, a*n ≤ r → r ≤ R*n →
      ∀ m : ℕ, (m:ℝ) ≤ meanAt q n r →
        let p := failureProb (Fin n) q r m
        let d := failureProb (Fin n) q r (m+1) - p
        max p (Real.sqrt n * d) ≤ C * Real.exp (-c * (meanAt q n r - m)^2 / n)
  criterion (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
      {r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, r n ≤ R*n) :
    GaussianEarly q r ↔ ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, a*n ≤ r n

end SparseColours
