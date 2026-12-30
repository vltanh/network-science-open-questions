module

public import SparseColours.ArticleDefs

@[expose] public section
open Finset
noncomputable section

namespace SparseColours

open Filter Topology

/-- Probability that a Poisson variable of mean twice the edge density
is at least q minus one. -/
def endpointTail (q : ℕ) (d : ℝ) : ℝ :=
  1 - Real.exp (-(((2:ℕ):ℝ)*d)) * ∑ j ∈ range (q-1), (((2:ℕ):ℝ)*d)^j / j.factorial

/-- Chord bounds for the critical edge density as the defect budget varies. -/
structure BudgetSlope : Prop where
  endpoint_bound (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s t R : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ R) :
    (q:ℝ) * (t-s) ≤ (endpointTail q (threshold q R))^2 * (threshold q t - threshold q s)
  strict_increment (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    (q:ℝ) * (t-s) < threshold q t - threshold q s
  upper (q : ℕ) [NeZero q] (hq : 3 ≤ q) {t z : ℝ} (ht : 0 ≤ t) (hz : 0 < z) :
    (1 - Real.exp (-z)) * threshold q t ≤ (q:ℝ) * (Real.log q + z*t)
  optimal (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    Tendsto (fun t : ℝ => threshold q t / t) atTop (𝓝 (q:ℝ))

end SparseColours
