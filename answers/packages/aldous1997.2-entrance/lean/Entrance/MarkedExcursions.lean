module

public import Entrance.Ranked

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped Classical
noncomputable section

namespace Entrance

open Forward Fluctuation Avoidance

lemma markReading {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (s : ℝ) (hs : 0 < s)
    (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) :
    markKernel s f (masses x G) =
      ∫ a, f (work (componentRow x G) a s) ∂clocks (componentRow x G) := by
  let A : Row n → Part n := fun a => marked a s
  let g : Part n → ℝ := fun M => f (∑ i ∈ reached G M, x i)
  let := is_prob hx
  have ha : ClockLaw x 1 (clocks x) id := by
    refine ⟨fun i => measurable_pi_apply i,fun D w hw => ?_⟩
    simpa using joint_survival hx D w hw
  rw [← markComponents n x s G f (fun i => (hx i).le)]
  have hr := Nested.graph_integral hx (s := fun _ : Fin 1 => s) (fun _ => hs) G
    (fun r => f (r 0))
  refine Eq.trans ?_ hr.symm
  change _ = ∫ a, g (A a) ∂clocks x
  rw [Nested.integral_fibers _ A (measurable_marked ha s)]
  refine sum_congr rfl fun M _ => ?_
  have h : (clocks x).real {a | A a = M} = draw x s M := by
    simpa only [one_mul,id_eq,A] using clock_draw ha s hs.le M
  rw [h]

/-- Marking the Brownian excursion lengths at rate s gives the first passage
law at level s, on bounded Lipschitz tests. See `cor:reference`. -/
theorem markedExcursions (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (s t : ℝ) (hs : 0 < s)
    (Z : Ω → MassSpace) (hZ : @Measurable Ω MassSpace _ (borel MassSpace) Z)
    (he : ∀ᵐ ω ∂μ, Forward.Excursions (basePath B t ω) (Z ω))
    (L : ℝ) (f : ℝ → ℝ) (hL : 0 ≤ L) (hB : ∃ C : ℝ, ∀ u, |f u| ≤ C)
    (hf : ∀ u v, |f u - f v| ≤ L * |u-v|) :
    (∫ ω, markKernel s f (Z ω) ∂μ) = ∫ ω, f (Forward.passage (basePath B t ω) s) ∂μ := by
  let := borel MassSpace
  let : BorelSpace MassSpace := ⟨rfl⟩
  obtain ⟨A,ha,_⟩ := uniformExample t
  have ht := (rankedCriterion Ω μ B hm hc hb t Z hZ he A).mpr ha
  obtain ⟨hlim,_,hcont⟩ := markContinuity s L f hs hL hf
  obtain ⟨C,hC⟩ := hB
  have hb' : ∀ z : MassSpace, |markKernel s f z| ≤ C := by
    intro z
    exact le_of_tendsto' (hlim z).abs fun m =>
      Marking.bounded hs (fun i => abs_nonneg (z i)) hC (range m)
  have h₁ := ht (markKernel s f) hcont ⟨C,hb'⟩
  rw [integral_map hZ.aemeasurable hcont.aestronglyMeasurable] at h₁
  have hfc : Continuous f := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨L,hL⟩) ?_).continuous
    intro u v
    rw [Real.dist_eq,Real.dist_eq]
    exact hf u v
  let F : (Fin 1 → ℝ) → ℝ := fun y => f (y 0)
  have hF : Continuous F := hfc.comp (continuous_apply _)
  have hB' : ∃ C, ∀ y, |F y| ≤ C := ⟨C,fun y => hC (y 0)⟩
  have h₂ := jointPassage A Ω μ B hm hc hb t ha 1 (fun _ => s) (fun _ => hs) F hF hB'
  apply tendsto_nhds_unique h₁
  apply h₂.congr
  intro n
  rw [← jointMark A n 1 (fun _ => s) (fun _ => hs) F hF hB',experiment]
  exact sum_congr rfl fun G _ => congrArg (A.ν n G * ·) (markReading _ (A.pos n) s hs G f).symm

end Entrance
