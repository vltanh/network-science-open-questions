module

public import MayerRatios.Defs

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Numerator of the Laplace transform of one gap. -/
def B (h p : ℝ) (s : ℂ) : ℂ :=
  p * Complex.exp (-s) + (1-(p:ℂ)) * Complex.exp (-(1+(h:ℂ))*s)

/-- Characteristic function of the renewal equation. -/
def H (h p : ℝ) (z s : ℂ) : ℂ := s - z * B h p s

/-- A simple pole separated from the rest by its real part. -/
def Leads (h p : ℝ) (z s : ℂ) : Prop :=
  H h p z s = 0 ∧ deriv (H h p z) s ≠ 0 ∧
    ∀ t, H h p z t = 0 → t ≠ s → t.re < s.re

/-- Partition function on an interval of length L. -/
def Z (h p L : ℝ) : ℂ → ℂ := gasSum (barrier h p) (Set.Icc 0 (fun _ => L))

/-- The transform identity includes absolute convergence on the inversion line. -/
def Laplace (h p : ℝ) : Prop :=
  ∀ z : ℂ, Continuous (fun L : ℝ => Z h p L z) ∧
    ∀ s : ℂ, ‖z‖ < s.re →
      let f := fun L : ℝ => Complex.exp (-s*L) * (Z h p L z - 1)
      IntegrableOn f (Set.Ici 0) ∧ (∫ L in Set.Ici 0, f L) = z / (s * H h p z s)

end
end MayerRatios.Barrier
