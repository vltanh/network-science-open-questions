module

public import MayerRatios.BarrierCut

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

/-- Low square barriers have no limiting zeros in the slit plane. -/
theorem lowBarrier {h : ℝ} (hh : 0 < h) (hw : h ≤ 1) :
    ∀ᶠ p : ℝ in 𝓝[≤] (1:ℝ), Repulsive (barrier h p) ∧
      ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, z.im ≠ 0 ∨ -radius (barrier h p) < z.re) →
        ∀ᶠ L : ℝ in atTop, ∀ z ∈ K, gasSum (barrier h p) (Set.Icc 0 (fun _ => L)) z ≠ 0 := by
  have hpos : ∀ᶠ p : ℝ in 𝓝[≤] 1, 0 < p :=
    (lt_mem_nhds zero_lt_one : ∀ᶠ p : ℝ in 𝓝 1, 0 < p).filter_mono nhdsWithin_le_nhds
  filter_upwards [noTie hh hw,hpos,self_mem_nhdsWithin] with p ht hp hp'
  let κ := square hh hw hp hp'
  obtain ⟨hf,hl⟩ := law_laplace κ
  have hr := (activityLaw (by decide) hf).1
  obtain ⟨P,ha,he,hi,hx⟩ := barrier_branch hh hw hp hp'
  have hd := lead_cut (κ := κ) hr ha he
    (fun _ hz _ => branch_no_tie hh hw hp hp' hr ha he hi hx ht hz)
  exact ⟨hf,fun K hk hK => withoutZeros hf hl hd K hk (fun ⦃z⦄ hz => hK z hz)⟩

end
end MayerRatios
