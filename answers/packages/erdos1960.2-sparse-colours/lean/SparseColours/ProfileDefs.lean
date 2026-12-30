module

public import SparseColours.DifferenceDefs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! The centred distribution function on a square-root mesh and its local limits. -/

@[expose] public section
open Filter Topology
open scoped Classical
noncomputable section

namespace SparseColours

/-- Edge count at a given signed distance from the mean in units of √n. -/
def profileIndex (q : ℕ) [NeZero q] (n r : ℕ) (x : ℝ) : ℕ :=
  ⌊meanAt q n r + Real.sqrt n * x⌋₊

/-- Order zero is the distribution function. Order one is the scaled point mass. -/
def meshProfile (q : ℕ) [NeZero q] (n r k : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt n)^k * (fwdDiff 1)^[k] (failureProb (Fin n) q r) (profileIndex q n r x)

/-- Subsequential limits on the square-root scale, including convergence of all
rescaled differences and pointwise estimates for the limiting density. -/
structure ProfileLaw : Prop where
  subsequence (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) {ρ r : ℕ → ℕ}
      (hρ : Tendsto ρ atTop atTop) (hr : ∀ᶠ j in atTop, r j ≤ R * ρ j) :
    ∃ (τ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono τ ∧
      ∀ x : ℝ, Tendsto (fun j => meshProfile q (ρ (τ j)) (r (τ j)) 0 x) atTop (𝓝 (F x))
  limits (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ b B C : ℝ, 0 < b ∧ 0 < B ∧ 0 < C ∧
    ∀ {ρ r : ℕ → ℕ} {F : ℝ → ℝ}, Tendsto ρ atTop atTop → (∀ᶠ j in atTop, r j ≤ R * ρ j) →
    (∀ x : ℝ, Tendsto (fun j => meshProfile q (ρ j) (r j) 0 x) atTop (𝓝 (F x))) →
      Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
      AnalyticOnNhd ℝ F Set.univ ∧
      (∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G Set.univ ∧ ∀ x : ℝ, G x = (F x : ℂ)) ∧
      (∀ x : ℝ, b * Real.exp (-B*x^2) ≤ deriv F x ∧
        (0 ≤ x → deriv F x ≤ B * Real.exp (-b*x^2))) ∧
      ∀ k : ℕ,
        TendstoLocallyUniformly (fun j => meshProfile q (ρ j) (r j) k) (iteratedDeriv k F) atTop ∧
        ∀ x : ℝ, |iteratedDeriv k F x| ≤ (C * Real.sqrt k)^k

end SparseColours
