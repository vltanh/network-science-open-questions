module

public import MayerRatios.CircleDomain
public import MayerRatios.CircleIntegral

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Continuation

/-- Holomorphic continuation of the pressure on the angular domain in physical units. -/
theorem pressureContinuation {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    ∃ P : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < radius f → HasSum (fun n => (mayer f n : ℂ) * z^n) (P z)) ∧
      ∀ z : ℂ, ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35) → DifferentiableAt ℂ P z := by
  obtain ⟨F,hs,hF⟩ := angularContinuation hd hf
  have hr := (activityLaw hd hf).1
  let I := fun w : ℂ => ∫ s in Set.Icc (0:ℝ) 1, F ((s:ℂ)*w)
  let g := fun z : ℂ => -z/(radius f:ℂ)
  refine ⟨fun z => z * I (g z),fun _ hz =>
    integrate hd hf hs (fun w hw => (hF w (disc hw)).continuousAt) hz,?_⟩
  intro z hz
  have hI : DifferentiableAt ℂ I (g z) := radial domain_open domain_star hF (mapped hr z hz)
  exact (hasDerivAt_id' z).differentiableAt.mul (hI.comp z (by unfold g; fun_prop))

end
end MayerRatios
