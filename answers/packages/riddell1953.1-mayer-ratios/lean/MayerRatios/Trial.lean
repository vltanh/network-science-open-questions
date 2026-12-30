module

public import MayerRatios.TrialRegions
public import MayerRatios.SiteVolume

@[expose] public section

namespace MayerRatios

open Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The even or odd sublattice in a free cube provides an explicit trial volume. -/
theorem freeTrial {L : ℝ} {j : ℕ} (hL : 1 ≤ L) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hroom : (j:ℝ) + u ≤ Real.sqrt 2 * L) :
    let N := ((j+1)^3+1)/2
    (u / (100 * L))^(3*N) ≤ gasCoeff hardCore (Counts.freeCube L) N := by
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  intro N
  let w := u / (100*L)
  have hw : 0 ≤ w := by unfold w; positivity
  obtain ⟨z,hp⟩ := Trial.select j
  let U := fun i : Fin N => Trial.region w (z i)
  have hr := Trial.room hL ⟨hu,hu'⟩ hroom
  have hs (i) : U i ⊆ Counts.freeCube L := Trial.region_inside hw hr (z i)
  have hv (i) : volume.real (U i) = w^3 := Trial.region_volume hw (z i)
  have h := siteVolume measurableSet_Icc (isCompact_Icc.measure_ne_top) U (fun _ => measurableSet_Icc)
    hs fun i k hne _ hx _ hy => Trial.region_apart hw (z.injective.ne hne) (hp i k) hx hy
  rw [prod_congr rfl (fun i _ => hv i),prod_const,card_univ,Fintype.card_fin,← pow_mul] at h
  exact h

end
end MayerRatios
