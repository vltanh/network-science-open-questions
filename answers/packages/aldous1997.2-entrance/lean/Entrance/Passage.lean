module

public import Entrance.Comparisons
public import Entrance.Observations

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

/-- Convergence of clock supremum laws along profiles gives the passage comparisons.
See `lem:profile-passage`. -/
theorem profilePassage (A : GraphArray) (s t p₁ : ℝ) (hs : 0 < s)
    (h : ProfileLimits A s t p₁) :
    LimitFacts A.N A.x A.q s t p₁ (A.observation s) := by
  intro ρ τ b c hρ hq hp
  obtain ⟨Ω, mΩ, μ, hμ, B, J, T, hf, hw⟩ := h ρ τ b c hρ hq hp
  refine ⟨_, _, ?_, processComparisons Ω μ B J T s t p₁ τ (b-jumpCubic c) c hs hp.nonneg hf⟩
  intro u hu
  have hm := (hf.measurable u hu).1
  have hb := passage_of_law (A := A) (ρ := ρ) hs hu (map_prob hm) (hw u hu)
  rw [real_map hm measurableSet_Ioi, real_map hm measurableSet_Ici] at hb
  exact hb

/-- The marked mass law at one intensity determines the input scaling.
See `thm:single-mark`. -/
theorem singleMarkConverse (A : GraphArray) (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hp : BrownianFacts s t p) (h : ProfileLimits A s t (p 1))
    (hobs : ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact graphNecessity A s t p hs hp (profilePassage A s t (p 1) hs h) hobs

/-- The weak component mass limit and the reference path law determine the input scaling.
See `thm:component-converse`. -/
theorem componentConverse (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s) (hp : BrownianFacts s t p)
    (h : ProfileLimits A s t (p 1)) (hA : MassLimit A μ) (hB : MassLimit B μ)
    (hr : ReferenceSuprema B s p) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by
  exact massNecessity A B μ s t p hs hp (profilePassage A s t (p 1) hs h) hA hB
    (referenceObservation B s p hs hp.continuousAt hr)

end Entrance
