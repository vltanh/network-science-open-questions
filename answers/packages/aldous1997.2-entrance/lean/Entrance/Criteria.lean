module

public import Entrance.Universal
public import Entrance.Scaling
public import Entrance.UniformRows
public import Entrance.WienerFacts

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance

open Wiener

/-- Scaled inputs give convergence of each running supremum. See `cor:reference`. -/
theorem scaledReference (A : GraphArray) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : IsPreBrownianReal (fun u ω => B ω u) μ)
    (s t : ℝ) (hs : 0 < s) (ha : Scaling A t) :
    ReferenceSuprema A s (fun u => μ.real {ω | s ≤ peak (basePath B t) u ω}) := by
  obtain ⟨hq,hp⟩ := scaledProfile A t ha
  have h := pureLaw hm hc hb
  have he : height B (jumpSum (fun _ => 0) (fun _ _ => 0)) t
      (1-jumpCubic (fun _ => 0)) = basePath B t := by
    funext ω w
    simp [height, jumpCubic, basePath, jumpSum, jumpPrefix]
  refine ⟨hq,?_⟩
  intro u hu
  have hm' := base_meas h t hu.le
  refine ⟨μ.map (peak (basePath B t) u), ⟨by rw [Measure.map_apply hm' MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    ?_,?_,?_⟩
  · rw [← he]
    exact profileSupremum A id t 1 (fun _ => 0) hp Ω μ B (fun _ _ => 0) h u hu
  · rw [map_measureReal_apply hm' measurableSet_Ioi]
    exact (wienerLaw Ω μ B hm hc hb s t hs).2.2 u hu
  · rw [map_measureReal_apply hm' measurableSet_Ici]
    rfl

/-- Convergence of the marked mass law at one fixed positive intensity characterizes the
entrance conditions. See `ext:mark`. -/
theorem markedCriterion (A : GraphArray) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (s t : ℝ) (hs : 0 < s) :
    (∀ u : ℝ, 0 < u → Tendsto (fun n => A.observation s n u) atTop
      (𝓝 (μ.real {ω | s ≤ peak (basePath B t) u ω}))) ↔ Scaling A t := by
  obtain ⟨hp,hw,_⟩ := wienerLaw Ω μ B hm hc hb s t hs
  constructor
  · intro ho
    exact (driverMarkConverse A s t _ hs hp
      (universalProfiles A s t _ Ω μ B hm hc hb hw) ho).2
  · intro ha
    exact referenceObservation A s _ hs hp.continuousAt
      (scaledReference A Ω μ B hm hc hb s t hs ha)

/-- The entrance conditions transfer across a common ranked mass limit. See `cor:common`. -/
theorem commonLimit (A G : GraphArray) (t : ℝ) (ν : @Measure MassSpace (borel MassSpace))
    (hG : Scaling G t) (ha : MassLimit A ν) (hg : MassLimit G ν)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → ℝ → ℝ) (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ) :
    Scaling A t := by
  have hp := (wienerLaw Ω μ B hm hc hb 1 t one_pos).1
  refine (markedCriterion A Ω μ B hm hc hb 1 t one_pos).mp ?_
  exact massTransfer A G ν 1 _ one_pos ha hg hp.continuousAt
    ((markedCriterion G Ω μ B hm hc hb 1 t one_pos).mpr hG)

/-- Use the forward entrance theorem to identify a given limit law. -/
theorem componentCriterion (A : GraphArray) (t : ℝ) (ν : @Measure MassSpace (borel MassSpace))
    (hforward : ∀ G : GraphArray, Scaling G t → MassLimit G ν)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → ℝ → ℝ) (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ) :
    MassLimit A ν ↔ Scaling A t := by
  obtain ⟨G,hg,_⟩ := uniformExample t
  exact ⟨fun hA => commonLimit A G t ν hg hA (hforward G hg) Ω μ B hm hc hb,hforward A⟩

end Entrance
