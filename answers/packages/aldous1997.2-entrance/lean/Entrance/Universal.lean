module

public import Entrance.Suprema

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

/-- One Brownian motion with the reference crossing properties supplies the driver limits for every array.
See `thm:universal-profiles`. -/
theorem universalProfiles (A : GraphArray) (s t p₁ : ℝ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ)
    (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (hw : WienerCrossings μ B s t p₁) : DriverLimits A s t p₁ := by
  intro ρ τ b c _ _ hp
  let ν := ProfileLaw.product μ c
  let W := fun (ω : Ω × (ℕ → ℝ)) => B ω.1
  have h : DriverLaw ν W Prod.snd c := ProfileLaw.lift_driver μ c hm hc hb
  exact ⟨Ω × (ℕ → ℝ), inferInstance, ν, inferInstance, W, Prod.snd, h,
    ProfileLaw.lift_crossings hw c, fun u hu => profileSupremum A ρ τ b c hp _ ν W Prod.snd h u hu⟩

end Entrance
