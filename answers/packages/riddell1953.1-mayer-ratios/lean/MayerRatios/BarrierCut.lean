module

public import MayerRatios.BarrierPersistence
public import MayerRatios.Logarithm

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Threshold Metric

/-- Simple dominance along the continuation excludes zeros on compact subsets. -/
theorem withoutZeros {κ : Fluid} {P : ℂ → ℂ} (hf : Repulsive κ.f) (hl : κ.Laplace)
    (hd : ∀ z ∈ cut (radius κ.f), κ.Leads z (P z))
    (K : Set ℂ) (hk : IsCompact K) (hK : K ⊆ cut (radius κ.f)) :
    ∀ᶠ L : ℝ in atTop, ∀ z ∈ K, κ.Z L z ≠ 0 := by
  have hr := (activityLaw (by decide) hf).1
  apply Dominance.compact_transfer hk
  intro z hz
  by_cases hz₀ : z = 0
  · subst z
    refine mem_prod_iff.mpr ⟨Set.univ,univ_mem,ball 0 _,ball_mem_nhds _ hr,?_⟩
    intro a h
    exact (volumeExp (by decide) hf measurableSet_Icc isCompact_Icc.measure_ne_top a.2
      (mem_ball_zero_iff.mp h.2).le).2.2.2.1
  obtain ⟨r,hr',hv⟩ := (dominant hl hz₀ (hd _ (hK hz))).2
  obtain ⟨T,hT⟩ := eventually_atTop.1 hv
  refine mem_prod_iff.mpr ⟨Set.Ici T,Ici_mem_atTop T,ball z r,ball_mem_nhds z hr',?_⟩
  exact fun a h => hT _ h.1 _ h.2

end
end MayerRatios.Barrier
