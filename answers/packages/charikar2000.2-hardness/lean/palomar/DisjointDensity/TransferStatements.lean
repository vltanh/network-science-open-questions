module

public import DisjointDensity.ProfileDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensityChallenge

open DisjointDensity

/-- A disjoint union of two sheets converts any maximum cut fraction into a balanced witness.
See `thm:dartProfile`. -/
theorem dartProfile (I U : Type) [Fintype I] [Fintype U]
    (v : I → U) (τ : Equiv.Perm I) (γ : ℝ)
    (hi : Function.Involutive τ) (hl : ∀ i, v i ≠ v (τ i)) (hγ : MaxFraction v τ γ) :
    Realizes (threeStep (sheets (project v)) (sheets (shuffle τ)))
      (shuffle (exchange I)) γ := by sorry

/-- A sparse simple regular graph inherits the calibrated score and spectral bound.
See `thm:transferGap`. -/
theorem transferGap (V K : Type) [Fintype V] [Field K] [Fintype K]
    (A P B E R : Kernel V) (L : V → V → Finset K)
    (D : ℕ) (d δ γ μ : ℝ)
    (hA : Stochastic A) (hP : Stochastic P) (hB : Stochastic B)
    (hc : Realizes (threeStep P B) R γ) (hμ : Calibration μ)
    (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hm : Near A P δ) (he : Near E (uniform V) δ)
    (hl : regularLabels L D) (hw : multiple L = times d (sparse A B E R μ)) :
    let G := simpleLift L
    let W := massScale K d
    let ε := liftError K D d δ
    Simple G ∧ Regular G (D * Fintype.card K) ∧
    Sandwich G (W * (γ + 1 / 2 + μ) - ε) (W * (γ + 1 / 2 + μ) + ε) ∧
    SpectralBound G (W * (1 + μ) + ε) := by sorry

end DisjointDensityChallenge
