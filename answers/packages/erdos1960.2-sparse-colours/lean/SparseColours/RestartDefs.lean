module

public import SparseColours.Quantiles
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
open scoped Classical
noncomputable section

namespace SparseColours

/-- Sum of the pre-crossing law through M possible crossing positions times
the mean fresh duration truncated at L, including the new crossing draw. -/
def restartPart (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r M L : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M, draws (fun x =>
    avg (charged q r x) * ∑ k ∈ Finset.range L, draws (feasible q r) k x) m
      (0 : Multiset (Pair V))

end SparseColours
