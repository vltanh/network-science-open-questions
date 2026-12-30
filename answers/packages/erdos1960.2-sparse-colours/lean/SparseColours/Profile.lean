module

public import SparseColours.ProfileCompact
public import SparseColours.ProfileDistribution
public import SparseColours.ProfileEntire
public import SparseColours.ProfileEstimates

/-! Subsequential local limits for the centred crossing law. -/

@[expose] public section
open Filter Topology
noncomputable section

namespace SparseColours

open Profiles

/-- The all-orders estimate gives smooth local limits, including full
convergence of differences along every pointwise convergent subsequence. -/
theorem profile_law (H : SharpDifferences) : ProfileLaw where
  subsequence q _ hq R _ _ hρ hr := by
    obtain ⟨_,_,he⟩ := estimates hq R H
    exact (he hρ hr).subsequence fun _ x => probability _ _ _ x
  limits q _ hq R := by
    obtain ⟨C,hC,he⟩ := estimates hq R H
    obtain ⟨b,B,hb,hB,hm⟩ := density hq R
    refine ⟨b,B,C,hb,hB,hC,?_⟩
    intro ρ r F hρ hr hf
    have hs := he hρ hr
    obtain ⟨hl,hu⟩ := endpoints hq hρ hr hs.location_at hf
    obtain ⟨ha,hg⟩ := entire hC (hs.differentiable hf) fun k => (hs.limit_bounds hf k).2
    have hd := hs.pointwise hf 1
    rw [iteratedDeriv_one] at hd
    exact ⟨hl,hu,ha,hg,hm hρ hr hs.location_at hd,hs.limit_bounds hf⟩

end SparseColours
