module

public import DisjointDensity.ProfileDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensityChallenge

open DisjointDensity

/-- Sparse transference from darts and local and global expanders. See `thm:graphGap`. -/
theorem graphGap (I U K : Type) [Fintype I] [Fintype U] [Field K] [Fintype K]
    (v : I → U) (τ : Equiv.Perm I) (γ : ℝ)
    (hi : Function.Involutive τ) (hl : ∀ i, v i ≠ v (τ i)) (hγ : MaxFraction v τ γ)
    (A E : Kernel (Bool × I)) (h b : ℕ) (μ δ : ℝ)
    (hA : Stochastic A) (hE : Stochastic E)
    (hc : ∀ i j, v i.2 ≠ v j.2 → A i j = 0) (he : ∀ i, E i i = 0)
    (ha : ∀ i j, ∃ n : ℕ, (n:ℝ) = h * A i j)
    (hen : ∀ i j, ∃ n : ℕ, (n:ℝ) = (h:ℝ)^2 * E i j)
    (hb : (b:ℝ) = (h:ℝ)^2 * μ) (hμ : coeff ≤ μ)
    (hδ : 0 ≤ δ) (hm : Near A (sheets (project v)) δ)
    (hm' : Near E (uniform _) δ) (hq : 2*h^2 + b ≤ Fintype.card K) :
    let D := 2*h^2 + b
    let W := massScale K ((h:ℝ)^2)
    let ε := liftError K D ((h:ℝ)^2) δ
    ∃ G : Arc ((Bool × I) × Fiber K), Simple G ∧ Regular G (D * Fintype.card K) ∧
      Sandwich G (W * (γ + 1/2 + μ) - ε) (W * (γ + 1/2 + μ) + ε) ∧
      SpectralBound G (W * (1 + μ) + ε) := by sorry

end DisjointDensityChallenge
