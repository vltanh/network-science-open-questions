module

public import CliqueSubdivisions.BareFull
public import CliqueSubdivisions.BranchBase

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

def cap (n : ℕ) (z : ℝ) := ⌊((n:ℝ)*z^3)^(1/128:ℝ)⌋₊

def work (B : ℕ) := 65536*(B+1)^8

end Bare
end CliqueSubdivisions
