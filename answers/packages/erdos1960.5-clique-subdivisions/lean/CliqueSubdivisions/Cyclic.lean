module

public import CliqueSubdivisions.CyclicLimit

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The union of components meeting the core has size asymptotic to nζ.
After the edges internal to the core are removed, all components have size o(nζ). -/
theorem cyclic_concentration (ζ : ℕ → ℝ) (hζ : ∀ᶠ n in atTop, 0 < ζ n)
    (hz : Tendsto ζ atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / Real.log n) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => prob (independent (ζ n / ((n:ℝ)*(1-Real.exp (-ζ n))+ζ n)))
      (fun S : EdgeSet n => ε*(n*ζ n) < |((cyc S).card:ℝ) - n*ζ n| ∨
        ∃ v, ε*(n*ζ n) < ((cluster S v).card:ℝ))) atTop (𝓝 0) := by
  exact Cyclic.combined hζ hz hg hε

end

end CliqueSubdivisions
