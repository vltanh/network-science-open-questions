module

public import MayerRatios.FlowPath

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Variation

/-- Radius comparison for extra interaction of prescribed total mass. -/
theorem addedMass {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hfg : f ≤ g) :
    limitingRadius f (mass g - mass f) ≤ radius g := by
  obtain ⟨y,hy⟩ := Set.nonempty_Ioo.mpr (radius_pos hf)
  refine csSup_le ⟨_, y, hy, rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  exact bound_shift hd hf hg hfg rfl hx.1 hx.2

end
end MayerRatios
