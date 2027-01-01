module
public import CliqueSubdivisions.BareReady
@[expose] public section

open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Bare

def volume {n : ℕ} (S : EdgeSet n) := 2*coreSize S + coreSurplus S

structure Regular {n : ℕ} (z δ : ℝ) (S : EdgeSet n) : Prop where
  low : (1-δ)*(surplusScale n z)/z ≤ volume S
  high : (volume S : ℝ) ≤ (1+δ)*(surplusScale n z)/z
  heavy : (1-δ)*(surplusScale n z)/6 ≤ supply (host S) 3
  square : (coreCost S:ℝ) - coreSurplus S ≤ (1+δ)*(surplusScale n z)/2
  total : (coreSurplus S:ℝ) ≤ surplusScale n z
  maximum : ¬ hubs (roots n z δ+1) 1 S

end CliqueSubdivisions.Bare
