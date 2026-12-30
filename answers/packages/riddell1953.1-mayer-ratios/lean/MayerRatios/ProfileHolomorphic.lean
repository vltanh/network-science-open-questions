module

public import MayerRatios.ProfileDomain
public import MayerRatios.ProfileLimit

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Normalized holomorphic logarithms converge throughout the common zero-free region. -/
theorem folnerDomain {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, 0 < volume.real (A n))
    (h : folner A) :
    let Ω := {z : ℂ | ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35)}
    ∃ (P : ℂ → ℂ) (p : ℕ → ℂ → ℂ), DifferentiableOn ℂ P Ω ∧
      (∀ z : ℂ, ‖z‖ < radius f → P z = ∑' n, (graphMayer f n : ℂ) * z^n) ∧
      (∀ j, DifferentiableOn ℂ (p j) Ω ∧ p j 0 = 0 ∧ ∀ z ∈ Ω,
        gasSum f (A j) z = Complex.exp ((volume.real (A j) : ℂ) * p j z)) ∧
      ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn p P atTop K := by
  apply Profile.limitDomain hd hf ha hv h
  exact fun n _ => regionDomain hd hf (ha n) (Shore.Translation.finite (hv n))

end
end MayerRatios
