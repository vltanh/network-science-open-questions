module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

/-! Breadth-first discovery in a random net. Vertices enter the queue in order
of discovery. A draw either finds a new vertex or consumes a line with no discovery. -/

@[expose] public section

namespace NetAccuracy

open Finset
open scoped BigOperators

/-- A sequence of independent uniform tickets for the full and reduced nets.
The full net has n+1 vertices and the reduced net has n. -/
abbrev Tape (n m : ℕ) := Fin m → Fin (n * (n + 1))

/-- The full net has n-k unseen vertices when k nonseeds have been discovered. -/
def large (n k : ℕ) := (n - k) * n

/-- The reduced net has n-1-k unseen vertices. -/
def small (n k : ℕ) := (n - 1 - k) * (n + 1)

/-- The threshold determines whether a draw finds a new vertex. -/
def step (g : ℕ → ℕ) (k u : ℕ) := if u < g k then k + 1 else k

variable {n m : ℕ}

/-- Total nonseed discoveries by a given draw. The process stays put at the end
of the tape. -/
def visits (g : ℕ → ℕ) (w : Tape n m) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if h : j < m then step g (visits g w j) (w ⟨j, h⟩).val else visits g w j

/-- Outdegrees are listed in discovery order, starting with the seed.
The budget is the total number of lines out of the first r vertices. -/
def budget (d : Fin (n+1) → ℕ) (r : ℕ) : ℕ :=
  ∑ i, if i.val < r then d i else 0

/-- The breadth-first count through a given depth, including the seed. -/
def reached (d : Fin (n+1) → ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => 1 + x (budget d (reached d x t))

/-- Number of draws used to determine the next breadth-first count. -/
def used (d : Fin (n+1) → ℕ) (x : ℕ → ℕ) (t : ℕ) := budget d (reached d x t)

/-- The expected number reached for the indicated discovery thresholds,
averaging over uniform discovery order and independent tickets. -/
noncomputable def expected (g : ℕ → ℕ) (d : Fin (n+1) → ℕ) (t : ℕ) : ℝ :=
  𝔼 σ : Equiv.Perm (Fin (n+1)), 𝔼 w : Tape n (∑ i, d i),
    (reached (d ∘ σ) (visits g w) t : ℝ)

/-- Expected number reached in the full net. -/
noncomputable def mean (d : Fin (n+1) → ℕ) (t : ℕ) := expected (large n) d t

/-- Average outdegree. -/
noncomputable def density (d : Fin (n+1) → ℕ) : ℝ := 𝔼 i, (d i : ℝ)

/-- Probability of avoiding a given target in one uniform draw. -/
noncomputable def avoid (n : ℕ) : ℝ := (n : ℝ) / (n + 1)

/-- One step of the scalar recurrence on expected counts. -/
noncomputable def update (n : ℕ) (a x : ℝ) :=
  (n : ℝ) + 1 - n * Real.exp (Real.log (avoid n) * (a * x))

/-- The scalar approximation starts with the seed. -/
noncomputable def prediction (n : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | t+1 => update n a (prediction n a t)

/-- Mean count missed in the next layer, written using the reduced net. -/
noncomputable def missed (d : Fin (n+1) → ℕ) (t : ℕ) : ℝ :=
  𝔼 σ : Equiv.Perm (Fin (n+1)), 𝔼 w : Tape n (∑ i, d i),
    n * avoid n ^ used (d ∘ σ) (visits (small n) w) t


/-- Ordinary line destinations, sampled from the full population. The seed has
label zero and remains in the occupied set throughout. -/
def occupied (u : Fin m → Fin (n+1)) : ℕ → Finset (Fin (n+1))
  | 0 => {0}
  | j+1 => if h : j < m then insert (u ⟨j, h⟩) (occupied u j) else occupied u j

/-- The number of nonseed labels seen on the first j lines. -/
def discoveries (u : Fin m → Fin (n+1)) (j : ℕ) := (occupied u j).card - 1

/-- Number of vertices with a choice of more than one outgoing line. -/
def hubs (d : Fin (n+1) → ℕ) := #{i | 1 < d i}


/-- Mean number of distinct nonseed targets in j independent draws. -/
noncomputable def occupancy (n j : ℕ) : ℝ := n * (1 - avoid n ^ j)

/-- Both the degree prefix and its occupancy stay above the diagonal with
a margin whenever the prefix has nearly its mean number of lines. -/
def Margin (n K R : ℕ) (a δ : ℝ) : Prop :=
  ∀ j ∈ Icc K R, ∀ b : ℕ, a * j - δ * j ≤ (b : ℝ) →
    (1+2*δ) * j ≤ occupancy n b

end NetAccuracy

open Finset NetAccuracy
open scoped BigOperators

namespace NetAccuracyChallenge

variable {n : ℕ} [NeZero n]

/-- Deleting a target expresses the entire mean deficit by the draw budget
of the reduced net. -/
theorem deletion (d : Fin (n+1) → ℕ) (t : ℕ) :
    (n : ℝ) + 1 - mean d (t+1) = missed d t := by sorry

omit [NeZero n] in
/-- The reached vertices use at most the mean degree times their expected
count in the reduced net. -/
theorem budget_bound (d : Fin (n+1) → ℕ) (t : ℕ) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), 𝔼 w : Tape n (∑ i, d i),
      (used (d ∘ σ) (visits (small n) w) t : ℝ)) ≤
      density d * expected (small n) d t := by sorry

/-- Whenever some line is available, increasing the population strictly
increases the expected number reached after any positive time. -/
theorem deletion_strict (d : Fin (n+1) → ℕ) (t : ℕ) (hd : 0 < ∑ i, d i) :
    expected (small n) d (t+1) < mean d (t+1) := by sorry

/-- The scalar update is an upper bound at every depth. -/
theorem step_upper (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d (t+1) ≤ update n (density d) (mean d t) := by sorry

/-- From the second step onward the update strictly overestimates the mean
whenever the total number of lines is positive. -/
theorem step_strict (d : Fin (n+1) → ℕ) (t : ℕ) (hd : 0 < ∑ i, d i) :
    mean d (t+2) < update n (density d) (mean d (t+1)) := by sorry

/-- Iterating the approximation gives a uniform upper bound at all depths. -/
theorem prediction_upper (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d t ≤ prediction n (density d) t := by sorry

/-- A fixed point above the seed count strictly bounds the true mean after
the second step. -/
theorem fixed_upper (d : Fin (n+1) → ℕ) (t : ℕ) (hd : 0 < ∑ i, d i)
    (r : ℝ) (hr : 1 ≤ r) (heq : update n (density d) r = r) :
    mean d (t+2) < r := by sorry

/-- Sampling ordinary line destinations gives the ticket exploration mean. -/
theorem word_bridge (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d t = 𝔼 σ : Equiv.Perm (Fin (n+1)), 𝔼 u : Fin (∑ i, d i) → Fin (n+1),
      (reached (d ∘ σ) (discoveries u) t : ℝ) := by sorry

/-- A short random mapping chain bounds the expected fraction reached if
few vertices send more than one line. -/
theorem birthday (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d t ^ 2 ≤ 2 * ((n : ℝ)+1) * ((hubs d : ℝ)+1)^2 := by sorry

omit [NeZero n] in
/-- A second moment bound for random degree prefixes. -/
theorem prefix_moment (d : Fin (n+1) → ℕ) (B : ℕ) (hd : ∀ i, d i ≤ B)
    (r : ℕ) (hr : r ≤ n+1) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), ((budget (d ∘ σ) r : ℝ) - r * density d)^2) ≤
      r * (B * density d) := by sorry

/-- A second moment bound for the number of discovered vertices. -/
theorem occupancy_moment (m j : ℕ) (hj : j ≤ m) :
    (𝔼 w : Tape n m, ((visits (large n) w j : ℝ) - occupancy n j)^2) ≤ j := by sorry

/-- Finite lower bound for degree lists with at least one line per vertex. -/
theorem positive_lower (d : Fin (n+1) → ℕ) (B K R : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hK : 2 ≤ K) (hr : 2*K ≤ R) (hR : R ≤ n)
    (hd : ∀ i, 1 ≤ d i) (hb : ∀ i, d i ≤ B) (h : Margin n K R (density d) δ) :
    (R : ℝ) * (1 - (2*K : ℝ)*(2*K+1)/(2*((n : ℝ)+1)) -
      2*((B : ℝ)+1)*density d/(δ^3*((K : ℝ)-1))) ≤ mean d (n+1) := by sorry

section Asymptotics

open Filter Topology Real

variable {a r b : ℝ}

/-- The curve has exactly one positive fixed point for each supercritical density. -/
theorem root (ha : 1 < a) : ∃! r : ℝ, 0 < r ∧ r = 1 - exp (-a*r) := by sorry

/-- At positive density the scalar recursion has one positive fixed point. -/
theorem prediction_root (n : ℕ) [NeZero n] (ha : 0 < a) :
    ∃! r : ℝ, 1 ≤ r ∧ update n a r = r := by sorry

/-- The finite positive fixed points converge to the positive branch. -/
theorem prediction_limit (A P : ℕ → ℝ) (ha : 1 < a) (hr : 0 < r)
    (he : r = 1-exp (-a*r)) (hd : Tendsto A atTop (𝓝 a))
    (hp : ∀ i, 1 ≤ P i) (h : ∀ i, update (i+1) (A i) (P i) = P i) :
    Tendsto (fun i => P i / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 r) := by sorry

variable (d : (i : ℕ) → Fin (i+1+1) → ℕ)

/-- Any constant larger than the positive root eventually bounds the mean
fraction, regardless of the degree allocation. -/
theorem eventually_upper (ha : 1 < a) (hr : 0 < r) (he : r = 1-Real.exp (-a*r))
    (hd : Tendsto (fun i => density (d i)) atTop (𝓝 a)) (hb : r < b) :
    ∀ᶠ i in atTop, mean (d i) (i+1+1) / (((i+1 : ℕ) : ℝ)+1) < b := by sorry

/-- The positive root is the exact large-population limit for all prescribed
positive lists with limiting mean a and a cap of order o(sqrt(population)). -/
theorem sharp_limit (B : ℕ → ℕ) (ha : 1 < a) (hr : 0 < r)
    (he : r = 1-Real.exp (-a*r)) (hd : Tendsto (fun i => density (d i)) atTop (𝓝 a))
    (hB : ∀ i j, d i j ≤ B i) (h1 : ∀ i j, 1 ≤ d i j)
    (hcap : Tendsto (fun i => ((B i : ℝ)+1)^2 / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun i => mean (d i) (i+1+1) / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 r) := by sorry

/-- Sparse branching forces a zero limit regardless of the number of lines
on the branching vertices. -/
theorem sparse_limit
    (h : Tendsto (fun i => ((hubs (d i) : ℝ)+1)^2 / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun i => mean (d i) (i+1+1) / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 0) := by sorry

end Asymptotics

end NetAccuracyChallenge
