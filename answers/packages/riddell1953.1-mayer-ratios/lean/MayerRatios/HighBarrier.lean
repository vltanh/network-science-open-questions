module

public import MayerRatios.BarrierDensity
public import MayerRatios.BarrierOver
public import MayerRatios.BarrierThreshold

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Metric

/-- Positive linear density of partition zeros in any prescribed narrow sector. -/
theorem highBarrier {h ε : ℝ} (hh : 0 < h) (hw : h ≤ 1) (he : 0 < ε) :
    ∀ᶠ p : ℝ in 𝓝[>] (0:ℝ), Repulsive (barrier h p) ∧
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, 0 < z.im ∧ z.im < ε * z.re) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
        zerosAtLeast (gasSum (barrier h p) (Set.Icc 0 (fun _ => L))) K (c*L) := by
  have hpos : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p := self_mem_nhdsWithin
  have hlt : ∀ᶠ p : ℝ in 𝓝[>] 0, p < 1 :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ p : ℝ in 𝓝 0, p < 1).filter_mono nhdsWithin_le_nhds
  filter_upwards [competitor hh hw he,hpos,hlt] with p hP hp hp'
  obtain ⟨a,r,hr,ha,he',P,hA,h₀,z,hz,s,hs,hb⟩ := hP
  let κ := square hh hw hp hp'.le
  obtain ⟨K,hK,hg,hw'⟩ := competitorZeros (κ := κ) he ha he' (M := 0)
    (sub_pos.mpr ha) h₀ hA hz hs hb
  exact ⟨(law_laplace κ).1,K,hK,fun w h => (hg w h).2,hw'⟩

end
end MayerRatios
