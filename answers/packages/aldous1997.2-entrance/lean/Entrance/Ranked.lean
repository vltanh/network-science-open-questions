module

public import Entrance.ForwardWeak
public import Entrance.JointPassage
public import Entrance.NestedJoint
public import Entrance.WienerExistence

@[expose] public section
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section

namespace Entrance
open Forward

/-- The ranked lengths exist as a measurable sequence and give the limiting law
exactly under the entrance conditions. See `thm:component`. -/
theorem entranceCriterion (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (t : ℝ) :
    letI := borel MassSpace
    ∃ Z : Ω → MassSpace, Measurable Z ∧
      (∀ᵐ ω ∂μ, Forward.Excursions (basePath B t ω) (Z ω)) ∧
      ∀ A : GraphArray, MassLimit A (μ.map Z) ↔ Scaling A t := by
  obtain ⟨hp,he⟩ := regularBase Ω μ B hm hc hb t
  have h : SamplingLaw μ (fun ω => passage (basePath B t ω)) t := by
    refine ⟨he,hp.mono fun _ hω => hω.2,?_⟩
    intro A ha m s hs F hF hB
    simp_rw [fun n => jointMark A n m s hs F hF hB]
    exact jointPassage A Ω μ B hm hc hb t ha m s hs F hF hB
  obtain ⟨Z,hZ,hz,hf⟩ := recover h (hp.mono fun _ hω => hω.1)
  exact ⟨Z,hZ,hz,fun A => componentCriterion A t _ hf Ω μ B hm hc hb⟩

/-- The criterion holds for any measurable enumeration in decreasing order
with multiplicity. See `thm:ranked`. -/
theorem rankedCriterion (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (t : ℝ)
    (Z : Ω → MassSpace) (_hZ : @Measurable Ω MassSpace _ (borel MassSpace) Z)
    (he : ∀ᵐ ω ∂μ, Forward.Excursions (basePath B t ω) (Z ω)) (A : GraphArray) :
    letI := borel MassSpace
    MassLimit A (μ.map Z) ↔ Scaling A t := by
  let := borel MassSpace
  obtain ⟨Y,hY,hp,hy⟩ := entranceCriterion Ω μ B hm hc hb t
  have h : Z =ᵐ[μ] Y := (he.and hp).mono fun ω hω =>
    excursionsUnique (basePath B t ω) _ _ hω.1 hω.2
  rw [Measure.map_congr h]
  exact hy A

/-- The limit law of any array satisfying the conditions can serve as reference.
See `thm:shared`. -/
theorem sharedCriterion (A G : GraphArray) (t : ℝ) (ν : @Measure MassSpace (borel MassSpace))
    (hG : Scaling G t) (hg : MassLimit G ν) :
    MassLimit A ν ↔ Scaling A t := by
  obtain ⟨Ω,_,μ,_,B,hm,hc,hb⟩ := Wiener.existsWiener
  obtain ⟨Z,hZ,_,hz⟩ := entranceCriterion Ω μ B hm hc hb t
  refine ⟨fun ha => commonLimit A G t ν hG ha hg Ω μ B hm hc hb,?_⟩
  intro ha f hf h
  have h₁ := ((hz A).mpr ha) f hf h
  have h₂ := ((hz G).mpr hG) f hf h
  rwa [← tendsto_nhds_unique h₂ (hg f hf h)]

end Entrance
