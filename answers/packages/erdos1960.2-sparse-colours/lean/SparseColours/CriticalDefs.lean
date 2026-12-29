module

public import SparseColours.RestartDefs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours

open Filter Topology

variable (q : ℕ) [NeZero q]

/-- Mean crossing index in the full simple graph process. -/
def meanAt (n r : ℕ) : ℝ :=
  avg fun ω : Fresh (Fin n) (n.choose 2) => total (feasible q r) 0 ω.val

/-- Edge density at the colourability threshold with a linear budget of s per vertex. -/
def threshold (s : ℝ) : ℝ :=
  limsup (fun n : ℕ => meanAt q n ⌊s * n⌋₊ / n) atTop

end SparseColours
