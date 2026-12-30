module

public import SparseColours.ShiftDefs
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section
open Filter
open scoped Classical
noncomputable section

namespace SparseColours

/-- Uniform estimates at every order for unit differences of fixed-size laws
and matching lower bounds for the failure distribution in the central window. -/
structure SharpDifferences : Prop where
  statistic (D Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ U : Multiset (Pair (Fin n)) → ℝ, ignoresLeaves U → (∀ x, |U x| ≤ 1) →
      ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → n ≤ D*m → m+k ≤ Γ*n →
        |(fwdDiff 1)^[k] (fun i => avg fun ω : Fresh (Fin n) i => U (edgeBag ω)) m| ≤
          (C * Real.sqrt ((k:ℝ)/n))^k
  failure (D Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r m k : ℕ,
      1 ≤ m → 1 ≤ k → n ≤ D*m → m+k ≤ Γ*n →
        |(fwdDiff 1)^[k] (failureProb (Fin n) q r) m| ≤
          (C * Real.sqrt ((k:ℝ)/n))^k
  central (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R k : ℕ) (hk : 1 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∃ m : ℕ, 1 ≤ m ∧ m+k ≤ n.choose 2 ∧ |(m:ℝ) - meanAt q n r| ≤ C * Real.sqrt n ∧
        c ≤ |(fwdDiff 1)^[k] (failureProb (Fin n) q r) m| * (Real.sqrt n)^k

end SparseColours
