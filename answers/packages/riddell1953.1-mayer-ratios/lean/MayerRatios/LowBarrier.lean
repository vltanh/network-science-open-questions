module

public import MayerRatios.BarrierPersistence
public import MayerRatios.Logarithm

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Metric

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
  refine ⟨hf,fun K hk hK => Dominance.compact_transfer hk ?_⟩
  intro z hz
  by_cases hz₀ : z = 0
  · subst z
    refine mem_prod_iff.mpr ⟨Set.univ,univ_mem,ball 0 _,ball_mem_nhds _ hr,?_⟩
    intro a h
    exact (volumeExp (by decide) hf measurableSet_Icc isCompact_Icc.measure_ne_top a.2
      (mem_ball_zero_iff.mp h.2).le).2.2.2.1
  obtain ⟨r,hr',hv⟩ := (dominant hl hz₀ (hd _ (hK _ hz))).2
  obtain ⟨T,hT⟩ := eventually_atTop.1 hv
  refine mem_prod_iff.mpr ⟨Set.Ici T,Ici_mem_atTop T,ball z r,ball_mem_nhds z hr',?_⟩
  exact fun a h => hT _ h.1 _ h.2

end
end MayerRatios
