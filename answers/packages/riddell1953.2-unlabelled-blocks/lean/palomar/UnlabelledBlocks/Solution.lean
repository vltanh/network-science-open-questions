module

public import UnlabelledBlocks.Transfer

public section

open SimpleGraph UnlabelledBlocks

namespace UnlabelledBlocksChallenge

open UnlabelledBlocks Finset Filter Topology
open scoped BigOperators Classical Pointwise

variable {n m r k t b N s : ℕ} {M L : ℕ → ℝ}

/-- Deleting fewer than r vertices preserves connectivity exactly when
every cut of sufficiently large support contains an edge. -/
theorem survives_iff (hr : r < n) (X : Graph n) :
    Survives X r ↔ Hits (cuts n r) X := by
  exact UnlabelledBlocks.survives_iff hr X

/-- The exact cut sieve for unlabelled r-connected graphs, after clearing
the factorial denominator. Taking r = 2 counts stars of order at least three. -/
theorem count_by_orbit_products (hr : r < n) (m : ℕ) :
    (connectedCount n m r : ℤ) * n.factorial =
      ∑ g : Equiv.Perm (Fin n), ∑ F ∈ (cuts n r).powerset,
        (-1 : ℤ) ^ #F * (orbitProduct g (pairs n) F).coeff m := by
  exact UnlabelledBlocks.count_by_orbit_products hr m

/-- A fixed connected graph is among the graphs in the external-orbit estimate. -/
theorem fixed_subset (hr : r < n) (m : ℕ) (g : Equiv.Perm (Fin n)) :
    {X ∈ (pairs n).powersetCard m | Survives X r ∧ g • X = X} ⊆
      protectedGraphs g m r := by
  exact UnlabelledBlocks.fixed_subset hr m g

/-- The handshaking bound makes the sum over orders finite for r positive. -/
theorem outside_support (hr : r < n) (hm : 2*m < n*r) :
    connectedCount n m r = 0 := by
  exact UnlabelledBlocks.outside_support hr hm

/-- A fixed external edge is a transposition. Such pairs are disjoint. -/
theorem single_orbit_bound (g : Equiv.Perm (Fin n)) :
    2 * #{O ∈ outerCycles g | #O = 1} ≤ #(moved g) := by
  exact UnlabelledBlocks.single_orbit_bound g

/-- Summing over invariant sets of external edges is bounded by an exponential
with a linear term for transpositions and a quadratic term for all other orbits. -/
theorem external_mass (g : Equiv.Perm (Fin n)) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∑ X ∈ (external g).powerset with g • X = X, u ^ #X ≤
      Real.exp ((#(moved g) : ℝ) / 2 * u + #(moved g) * n * u ^ 2) := by
  exact UnlabelledBlocks.external_mass g hu hu'

/-- Cost of selecting s edges before choosing the remaining m minus s edges. -/
theorem choose_shift (hs : s ≤ m) (hm : m < N) :
    (N.choose (m - s) : ℝ) ≤ N.choose m * ((m : ℝ) / (N - (m : ℝ))) ^ s := by
  exact UnlabelledBlocks.choose_shift hs hm

/-- Removing one available vertex in the labelled comparison. -/
theorem labelled_step (hn : 2 ≤ n) (hm : m ≤ n.choose 2) :
    labelledWeight (n-1) m ≤
      labelledWeight n m * n * Real.exp (-2 * m / (n : ℝ)) := by
  exact UnlabelledBlocks.labelled_step hn hm

/-- A finite bound for a term in Burnside's sum. With θ at least one,
put z = m/(N-m), u = z θ², where N counts the pairs on fixed vertices. -/
theorem protected_bound (g : Equiv.Perm (Fin n)) (r : ℕ) {m : ℕ} {θ z u : ℝ}
    (hm : m < #(internal g)) (hθ : 1 ≤ θ)
    (hz : z = (m : ℝ) / (#(internal g) - (m : ℝ)))
    (hu : u = z * θ ^ 2) (hu' : u ≤ 1) :
    (#(protectedGraphs g m r) : ℝ) * θ ^ (#(moved g) * r) ≤
      (#(internal g)).choose m * Real.exp
        ((#(moved g) : ℝ) / 2 * u + #(moved g) * n * u ^ 2) := by
  exact UnlabelledBlocks.protected_bound g r hm hθ hz hu hu'

/-- For k+1 edge orbits and k+1+b edges the b lost variables each cost
at most ρ relative to the unrestricted composition count. -/
theorem chain_deficit (w : Fin (k+1) → ℕ) (hw : ∀ i, 0 < w i)
    (hb : ∑ i, w i = k + 1 + b) {ρ : ℝ} (hr : 0 ≤ ρ)
    (hk : ((k+b : ℕ) : ℝ) ≤ ((t : ℝ)+1) * ρ) :
    (#(chainAssignments w t) : ℝ) ≤ (((∑ i, w i) + t - 1).choose t : ℝ) * ρ ^ b := by
  exact UnlabelledBlocks.chain_deficit w hw hb hr hk

/-- Normalization by the all-singleton count with k+3 edges. -/
theorem equal_chain_window (k t : ℕ) :
    (t+k+2).choose (k+2) * (k+2) ≤ (t+k+2) * (2 * equalChainSum k t) ∧
    (t+k+2) * (2 * equalChainSum k t) ≤
      (t+k+2).choose (k+2) * (k+2) + (t+k+2) * (t+k).choose k := by
  exact UnlabelledBlocks.equal_chain_window k t

/-- A uniform relative error on the central window combines with the
normalized tail estimate to give a relative asymptotic for the total count. -/
theorem size_transfer (h : OrderEstimate r M L) :
    Tendsto (fun m => (sizeCount m r : ℝ) / (M m * Real.exp (-partialExp r (L m))))
      atTop (𝓝 1) := by
  exact UnlabelledBlocks.size_transfer h

/-- Conditional form of the sharp Walsh and Wright ratio. Both window
estimates use the same M and L. Their windows and error bounds may differ. -/
theorem order_ratio (hr : 0 < r) (hM : ∀ᶠ m in atTop, 0 < M m)
    (hL : Tendsto L atTop atTop) (h0 : OrderEstimate r M L)
    (h1 : OrderEstimate (r+1) M L) :
    Tendsto (fun m => (sizeCount m (r+1) : ℝ) / sizeCount m r /
      Real.exp (-(L m ^ r / r.factorial))) atTop (𝓝 1) ∧
    Tendsto (fun m => (sizeCount m (r+1) : ℝ) / sizeCount m r) atTop (𝓝 0) := by
  exact UnlabelledBlocks.order_ratio hr hM hL h0 h1

end UnlabelledBlocksChallenge
