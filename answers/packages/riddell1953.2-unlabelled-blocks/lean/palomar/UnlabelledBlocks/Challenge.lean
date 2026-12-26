module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Vertex cuts, permutation cycles and the unlabelled graph count. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

variable {G A : Type} [Group G] [Fintype G] [DecidableEq A] [MulAction G A]

/-- A finite orbit, used both for labelled graphs and for individual edges. -/
def copies (G : Type) [Group G] [Fintype G] [MulAction G A] (x : A) : Finset A :=
  univ.image fun g : G => g • x

/-- Select whole cycles avoiding every forbidden cut.
The cardinality is the coefficient of degree m in the orbit product. -/
def selections (g : G) (E : Finset A) (F : Finset (Finset A)) (m : ℕ) :
    Finset (Finset (Finset A)) :=
  let cycles := (E.image (copies (Subgroup.zpowers g))).filter fun O =>
    ∀ D ∈ F, Disjoint D O
  cycles.powerset.filter fun S => ∑ O ∈ S, #O = m

/-- Generating polynomial of admissible orbit unions. -/
def orbitProduct (g : G) (E : Finset A) (F : Finset (Finset A)) : Polynomial ℤ :=
  ∏ O ∈ E.image (copies (Subgroup.zpowers g)) with ∀ D ∈ F, Disjoint D O,
    (1 + Polynomial.X ^ #O)

/-- A family of potential edges meets all prescribed cuts. -/
def Hits (D : Finset (Finset A)) (X : Finset A) : Prop :=
  ∀ d ∈ D, ¬Disjoint d X

/-- Labelled simple graphs use two-element subsets as edges. -/
abbrev Graph (n : ℕ) := Finset (Finset (Fin n))

/-- All available edges of order n. -/
def pairs (n : ℕ) : Graph n := (univ : Finset (Fin n)).powersetCard 2

variable {n r m : ℕ}

/-- The complete cut between the two survivor classes. -/
def crossEdges (U V : Finset (Fin n)) : Graph n :=
  (U ×ˢ V).image fun p => {p.1, p.2}

/-- Deletion of fewer than r vertices followed by a nontrivial partition. -/
def cuts (n r : ℕ) : Finset (Graph n) :=
  {D | ∃ U V : Finset (Fin n), U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧
    n < #U + #V + r ∧ crossEdges U V = D}

/-- The graph induced on a set of surviving vertices. -/
def onVertices (X : Graph n) (W : Finset (Fin n)) : SimpleGraph W where
  Adj i j := i ≠ j ∧ {i.val, j.val} ∈ X
  symm := by
    constructor
    rintro a b ⟨hne, he⟩
    exact ⟨hne.symm, by rw [pair_comm]; exact he⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Connectivity by vertex deletion. Use n > r in the enumeration. -/
def Survives (X : Graph n) (r : ℕ) : Prop :=
  ∀ W : Finset (Fin n), n < #W + r → (onVertices X W).Connected

/-- Number of distinct isomorphism classes, using vertex permutations. -/
def connectedCount (n m r : ℕ) : ℕ :=
  #((((pairs n).powersetCard m).filter fun X => Survives X r).image
    (copies (Equiv.Perm (Fin n))))

/-- Vertices moved by a permutation. -/
def moved (g : Equiv.Perm (Fin n)) : Finset (Fin n) := {x | g • x ≠ x}

/-- The pairs having both endpoints fixed. -/
def internal (g : Equiv.Perm (Fin n)) : Graph n :=
  (univ \ moved g).powersetCard 2

/-- All remaining pairs touch a moved vertex. -/
def external (g : Equiv.Perm (Fin n)) : Graph n :=
  pairs n \ internal g

/-- Orbits on pairs touching at least one moved vertex. -/
def outerCycles (g : Equiv.Perm (Fin n)) : Finset (Graph n) :=
  (external g).image (copies (Subgroup.zpowers g))

/-- Fixed labelled graphs in which every moved vertex has degree at least r. -/
def protectedGraphs (g : Equiv.Perm (Fin n)) (m r : ℕ) : Finset (Graph n) :=
  {X ∈ (pairs n).powersetCard m | g • X = X ∧ ∀ i ∈ moved g, r ≤ #{e ∈ X | i ∈ e}}

/-- Weight of all labelled graphs after dividing by n factorial. -/
def labelledWeight (n m : ℕ) : ℝ :=
  ((n.choose 2).choose m : ℝ) / n.factorial

/-- Truncated exponential polynomial in the connectivity exponent. -/
def partialExp (r : ℕ) (x : ℝ) := ∑ i ∈ range r, x ^ i / i.factorial

/-- Number of unlabelled r-connected graphs at fixed edge count, r positive. -/
def sizeCount (m r : ℕ) : ℕ :=
  ∑ v ∈ range (2 * m + 1) with r < v, connectedCount v m r

/-- Positive integer cycle sizes weight the internal vertices on each chain.
Admissible vectors for a simple subdivision are a subset of these assignments. -/
def chainAssignments {k : ℕ} (w : Fin (k + 1) → ℕ) (t : ℕ) :
    Finset (Fin (k + 1) → Fin (t + 1)) :=
  {a | ∑ i, w i * (a i).val = t}

/-- Two equal chains leave the remaining vertices on k+1 free chains. -/
def equalChainSum (k t : ℕ) : ℕ :=
  ∑ i ∈ range (t+1), if Even (t-i) then (i+k).choose k else 0

open Filter Topology

/-- Normalize the count at each order v using the common scale M and
the truncated exponential parameter L for the fixed size m. -/
def slice (r : ℕ) (M L : ℕ → ℝ) (m v : ℕ) : ℝ :=
  (connectedCount v m r : ℝ) / (M m * Real.exp (-partialExp r (L m)))

/-- Central approximation and tail hypotheses for summing over orders.
The weights q on W model the normalized local probabilities. -/
def OrderEstimate (r : ℕ) (M L : ℕ → ℝ) : Prop :=
  ∃ (W : ℕ → Finset ℕ) (q : ℕ → ℕ → ℝ) (ε : ℕ → ℝ),
    Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun m => ∑ v ∈ W m, q m v) atTop (𝓝 1) ∧
    Tendsto (fun m => ∑ v ∈ {v ∈ range (2*m+1) | r < v} \ W m,
      slice r M L m v) atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, W m ⊆ {v ∈ range (2*m+1) | r < v} ∧
      ∀ v ∈ W m, |slice r M L m v - q m v| ≤ ε m * q m v

end

end UnlabelledBlocks

namespace UnlabelledBlocksChallenge

open UnlabelledBlocks Finset Filter Topology
open scoped BigOperators Classical Pointwise

variable {n m r k t b N s : ℕ} {M L : ℕ → ℝ}

/-- Deleting fewer than r vertices preserves connectivity exactly when
every cut of sufficiently large support contains an edge. -/
theorem survives_iff (hr : r < n) (X : Graph n) :
    Survives X r ↔ Hits (cuts n r) X := by sorry

/-- The exact cut sieve for unlabelled r-connected graphs, after clearing
the factorial denominator. Taking r = 2 counts stars of order at least three. -/
theorem count_by_orbit_products (hr : r < n) (m : ℕ) :
    (connectedCount n m r : ℤ) * n.factorial =
      ∑ g : Equiv.Perm (Fin n), ∑ F ∈ (cuts n r).powerset,
        (-1 : ℤ) ^ #F * (orbitProduct g (pairs n) F).coeff m := by sorry

/-- A fixed connected graph is among the graphs in the external-orbit estimate. -/
theorem fixed_subset (hr : r < n) (m : ℕ) (g : Equiv.Perm (Fin n)) :
    {X ∈ (pairs n).powersetCard m | Survives X r ∧ g • X = X} ⊆
      protectedGraphs g m r := by sorry

/-- The handshaking bound makes the sum over orders finite for r positive. -/
theorem outside_support (hr : r < n) (hm : 2*m < n*r) :
    connectedCount n m r = 0 := by sorry

/-- A fixed external edge is a transposition. Such pairs are disjoint. -/
theorem single_orbit_bound (g : Equiv.Perm (Fin n)) :
    2 * #{O ∈ outerCycles g | #O = 1} ≤ #(moved g) := by sorry

/-- Summing over invariant sets of external edges is bounded by an exponential
with a linear term for transpositions and a quadratic term for all other orbits. -/
theorem external_mass (g : Equiv.Perm (Fin n)) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∑ X ∈ (external g).powerset with g • X = X, u ^ #X ≤
      Real.exp ((#(moved g) : ℝ) / 2 * u + #(moved g) * n * u ^ 2) := by sorry

/-- Cost of selecting s edges before choosing the remaining m minus s edges. -/
theorem choose_shift (hs : s ≤ m) (hm : m < N) :
    (N.choose (m - s) : ℝ) ≤ N.choose m * ((m : ℝ) / (N - (m : ℝ))) ^ s := by sorry

/-- Removing one available vertex in the labelled comparison. -/
theorem labelled_step (hn : 2 ≤ n) (hm : m ≤ n.choose 2) :
    labelledWeight (n-1) m ≤
      labelledWeight n m * n * Real.exp (-2 * m / (n : ℝ)) := by sorry

/-- A finite bound for a term in Burnside's sum. With θ at least one,
put z = m/(N-m), u = z θ², where N counts the pairs on fixed vertices. -/
theorem protected_bound (g : Equiv.Perm (Fin n)) (r : ℕ) {m : ℕ} {θ z u : ℝ}
    (hm : m < #(internal g)) (hθ : 1 ≤ θ)
    (hz : z = (m : ℝ) / (#(internal g) - (m : ℝ)))
    (hu : u = z * θ ^ 2) (hu' : u ≤ 1) :
    (#(protectedGraphs g m r) : ℝ) * θ ^ (#(moved g) * r) ≤
      (#(internal g)).choose m * Real.exp
        ((#(moved g) : ℝ) / 2 * u + #(moved g) * n * u ^ 2) := by sorry

/-- For k+1 edge orbits and k+1+b edges the b lost variables each cost
at most ρ relative to the unrestricted composition count. -/
theorem chain_deficit (w : Fin (k+1) → ℕ) (hw : ∀ i, 0 < w i)
    (hb : ∑ i, w i = k + 1 + b) {ρ : ℝ} (hr : 0 ≤ ρ)
    (hk : ((k+b : ℕ) : ℝ) ≤ ((t : ℝ)+1) * ρ) :
    (#(chainAssignments w t) : ℝ) ≤ (((∑ i, w i) + t - 1).choose t : ℝ) * ρ ^ b := by sorry

/-- Normalization by the all-singleton count with k+3 edges. -/
theorem equal_chain_window (k t : ℕ) :
    (t+k+2).choose (k+2) * (k+2) ≤ (t+k+2) * (2 * equalChainSum k t) ∧
    (t+k+2) * (2 * equalChainSum k t) ≤
      (t+k+2).choose (k+2) * (k+2) + (t+k+2) * (t+k).choose k := by sorry

/-- A uniform relative error on the central window combines with the
normalized tail estimate to give a relative asymptotic for the total count. -/
theorem size_transfer (h : OrderEstimate r M L) :
    Tendsto (fun m => (sizeCount m r : ℝ) / (M m * Real.exp (-partialExp r (L m))))
      atTop (𝓝 1) := by sorry

/-- Conditional form of the sharp Walsh and Wright ratio. Both window
estimates use the same M and L. Their windows and error bounds may differ. -/
theorem order_ratio (hr : 0 < r) (hM : ∀ᶠ m in atTop, 0 < M m)
    (hL : Tendsto L atTop atTop) (h0 : OrderEstimate r M L)
    (h1 : OrderEstimate (r+1) M L) :
    Tendsto (fun m => (sizeCount m (r+1) : ℝ) / sizeCount m r /
      Real.exp (-(L m ^ r / r.factorial))) atTop (𝓝 1) ∧
    Tendsto (fun m => (sizeCount m (r+1) : ℝ) / sizeCount m r) atTop (𝓝 0) := by sorry

end UnlabelledBlocksChallenge
