module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

namespace RamseyScan

open Finset

variable {α : Type}

/-- Each colour has a family of forbidden monochromatic sets. -/
abbrev Family (α : Type) := Bool → Finset (Finset α)

def Mono (x : α → Bool) (c : Bool) (F : Finset α) : Prop :=
  ∀ v ∈ F, x v = c

/-- State before the visit at time t, given the initial and final colours. -/
def atTime (x : α → Bool) (τ : α → ℕ) (d : α → Bool) (t : ℕ) (v : α) : Bool :=
  if τ v < t then d v else x v

/-- A forbidden set of colour c containing v. -/
def Active (H : Family α) (x : α → Bool) (c : Bool) (v : α) : Prop :=
  ∃ F ∈ H c, v ∈ F ∧ Mono x c F

/-- Changing v from c would create a forbidden set of the other colour. -/
def Blocked (H : Family α) (x : α → Bool) (c : Bool) (v : α) : Prop :=
  ∃ F ∈ H (!c), v ∈ F ∧ ∀ w ∈ F, w ≠ v → x w = !c

/-- Integer ranks encode distinct visit times. T and P are exclusive cutoffs. -/
def Run (H : Family α) (x : α → Bool) (τ : α → ℕ) (P : ℕ) (d : α → Bool) : Prop :=
  ∀ v, d v ≠ x v ↔ τ v < P ∧ Active H (atTime x τ d (τ v)) (x v) v ∧
    ¬ Blocked H (atTime x τ d (τ v)) (x v) v

/-- Simultaneous updates at equal ranks, used below only with distinct ranks. -/
noncomputable def scan (H : Family α) (x : α → Bool) (τ : α → ℕ) : ℕ → α → Bool := by
  classical
  exact Nat.rec x fun t d v =>
    if τ v = t ∧ Active H d (x v) v ∧ ¬ Blocked H d (x v) v then !x v else d v

def Permanent (H : Family α) (τ : α → ℕ) (P : ℕ) : Prop :=
  ∀ i, ∀ F ∈ H i, ∃ v ∈ F, P ≤ τ v

/-- A retained root (none) and its labelled causes (some v). Blockers have type B. -/
structure Fragment (α : Type) where
  isFinal : Bool
  nodes : Finset (Option α)
  blockers : Finset (Option α)
  cells : Option α → Finset α

instance [Fintype α] [DecidableEq α] : Fintype (Fragment α) :=
  derive_fintype% _

def cutoff (τ : α → ℕ) (P : ℕ) (q : Option α) : ℕ := q.elim P τ

/-- Necessary tests that use the trajectory only through the early cutoff.
Every nonroot node has an earlier label than some parent of opposite type.
At a nonroot blocker the label of a changed pair must be present. -/
def Tests (H : Family α) (x : α → Bool) (τ : α → ℕ) (T P h : ℕ)
    (c : Bool) (early : α → Bool) (w : Fragment α) : Prop :=
  none ∈ w.nodes ∧ w.blockers ⊆ w.nodes ∧
  (if w.isFinal then none ∉ w.blockers ∧ #w.nodes < h
   else h ≤ #w.nodes ∧ #w.nodes < 2*h) ∧
  (∀ q ∉ w.nodes, w.cells q = ∅) ∧ Set.InjOn w.cells w.nodes ∧
  (∀ q ∈ w.nodes, q ∈ w.blockers →
    w.cells q ∈ H (!c) ∧
    (∀ v ∈ w.cells q, P ≤ τ v → x v = !c) ∧
    (∃ u ∈ w.cells q, ∃ v ∈ w.cells q, u ≠ v ∧
      T ≤ τ u ∧ T ≤ τ v ∧ x u = c ∧ x v = c) ∧
    (q ≠ none → ∀ v ∈ w.cells q, some v ∉ w.nodes → early v = !c)) ∧
  (∀ q ∈ w.nodes, q ∉ w.blockers →
    w.cells q ∈ H c ∧ Mono x c (w.cells q) ∧ Mono early c (w.cells q) ∧
    (q ≠ none ∨ w.isFinal = true →
      ∀ v ∈ w.cells q, some v ∉ w.nodes → τ v < cutoff τ P q →
      Blocked H (atTime x τ early (min T (τ v))) c v)) ∧
  ∀ v, some v ∈ w.nodes →
    v ∈ w.cells (some v) ∧ T ≤ τ v ∧ τ v < P ∧ x v = c ∧
    (∃ q ∈ w.nodes, v ∈ w.cells q ∧ τ v < cutoff τ P q ∧
      (some v ∈ w.blockers ↔ q ∉ w.blockers)) ∧
    (some v ∈ w.blockers → ∃ u ∈ w.cells (some v),
      some u ∈ w.nodes ∧ some u ∉ w.blockers ∧ τ u < τ v) ∧
    (∀ u ∈ w.cells (some v), some u ∈ w.nodes →
      (some u ∈ w.blockers ↔ some v ∈ w.blockers) → τ v ≤ τ u)

end RamseyScan

noncomputable section

namespace RamseyScan

open Finset Filter Real

variable {α : Type}

/-- A weighted finite event and simultaneous avoidance of indexed events. -/
def mass (w : α → ℝ) (A : Finset α) : ℝ := ∑ x ∈ A, w x

def clear {ι : Type} [Fintype α] [DecidableEq α] (E : ι → Finset α)
    (S : Finset ι) : Finset α :=
  univ.filter fun x => ∀ i ∈ S, x ∉ E i

/-- Independence requirements at a node and a neighbouring pair of nodes. -/
def LocalLaw {ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (w : α → ℝ) (E : ι → Finset α) (N : ι → Finset ι) : Prop :=
  (∀ i, i ∉ N i) ∧
  (∀ i S, i ∉ S → Disjoint S (N i) →
    mass w (E i ∩ clear E S) = mass w (E i) * mass w (clear E S)) ∧
  (∀ i, ∀ j ∈ N i, ∀ S, i ∉ S → j ∉ S → Disjoint S (N i ∪ N j) →
    mass w (E i ∩ E j ∩ clear E S) = mass w (E i ∩ E j) * mass w (clear E S))

/-- Probability generating function for a Poisson variable of mean λ. -/
def pgf (μ z : ℝ) : ℝ :=
  ∑' r : ℕ, (exp (-μ) * μ^r / r.factorial) * z^r

/-- A list of vertex sets, tracking the vertices exposed so far. -/
def oldVertices [DecidableEq α] (A : Finset α) : List (Finset α) → ℕ
  | [] => 0
  | B :: tail => #(A ∩ B) + oldVertices (A ∪ B) tail

/-- A finite sample consists of colours, time intervals and a permutation. -/
abbrev Sample (α : Type) := (α → Bool) × (α → Fin 3) × Equiv.Perm α

def stride (α : Type) [Fintype α] : ℕ := Fintype.card α + 1

/-- A bucket for each of the early, late and unvisited intervals, with a random order. -/
def clock [Fintype α] (ω : Sample α) (v : α) : ℕ :=
  (ω.2.1 v).val * stride α + ((Fintype.equivFin α) (ω.2.2 v)).val

def markWeight [Fintype α] (p e l : ℝ) (ω : Sample α) : ℝ :=
  (∏ v : α, if ω.1 v then p else 1-p) *
  ∏ v : α, if ω.2.1 v = 0 then e else if ω.2.1 v = 1 then l else 1-e-l

/-- Pair variables are unordered two-element sets. -/
abbrev Pair (n : ℕ) := ↥((univ : Finset (Fin n)).powersetCard 2)

def pairs {n : ℕ} (U : Finset (Fin n)) : Finset (Pair n) :=
  univ.filter fun e => e.val ⊆ U

def order (k a : ℕ) (i : Bool) : ℕ := if i then k+a else k

def target (n k a : ℕ) : Family (Pair n) :=
  fun i => (univ.powersetCard (order k a i)).image pairs

def Avoids (n k a : ℕ) : Prop :=
  ∃ x : Pair n → Bool, ∀ i, ∀ F ∈ target n k a i, ¬ Mono x i F

def possible {n : ℕ} (k a : ℕ) (ω : Sample (Pair n)) (i : Bool)
    (U : Finset (Fin n)) : Prop :=
  #U = order k a i ∧ ∀ v ∈ pairs U, 2 * stride (Pair n) ≤ clock ω v → ω.1 v = i

/-- The geometric event in the counting argument. -/
def Regular {n : ℕ} (k a L₀ L r : ℕ) (ω : Sample (Pair n)) : Prop :=
  (∀ i, ∀ F ∈ target n k a i,
    #F < 2 * #(F.filter fun v => 2 * stride (Pair n) ≤ clock ω v)) ∧
  (∀ i U, possible k a ω i U → ∀ j V, possible k a ω j V →
    #(U ∩ V) ≤ L₀ ∨ (i = j ∧ #(U \ V) ≤ L₀ ∧ #(V \ U) ≤ L₀)) ∧
  (∀ i U, possible k a ω i U →
    ∃ S : Finset (Fin n), U ⊆ S ∧ #S ≤ order k a i + L ∧
      ∀ V, possible k a ω i V → #(U \ V) ≤ L₀ → V ⊆ S) ∧
  ∀ i U, possible k a ω i U →
    ∀ S : Finset (Fin n), U ⊆ S → #S ≤ order k a i + L →
      #((pairs S).filter fun v => clock ω v < stride (Pair n)) ≤ r

/-- The count is one outside the regularity event. Inside it, sum all candidate
fragments passing the tests, with no late decisions used in the tests. -/
def count {n : ℕ} (k a h L₀ L r : ℕ) (ω : Sample (Pair n)) : ℕ := by
  classical
  exact if Regular k a L₀ L r ω then
    #((univ : Finset (Bool × Fragment (Pair n))).filter fun b =>
      Tests (target n k a) ω.1 (clock ω) (stride (Pair n)) (2 * stride (Pair n)) h b.1
        (scan (target n k a) ω.1 (clock ω) (stride (Pair n))) b.2)
  else 1

def average (n k a h L₀ L r : ℕ) (p e l : ℝ) : ℝ :=
  (∑ ω : Sample (Pair n), markWeight p e l ω * count k a h L₀ L r ω) /
    ∑ ω : Sample (Pair n), markWeight p e l ω

/-- Node contributions with a factor of two per nonroot node. -/
def next (D σ ξ T Q : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (2*D * ∫ t in T..T+Q*k, (exp (-σ*t) + exp (-ξ*k)) * exp ((t-T)*p.2),
   2*D * (exp p.1 - 1 + exp (-ξ*k)))

def series (D σ ξ T Q : ℝ) (k j : ℕ) : ℝ × ℝ :=
  (next D σ ξ T Q k)^[j] (0,0)

/-- Final and truncated root contributions, evaluated with a depth cap of twice h. -/
def rootTerms (D σ ξ T Q : ℝ) (k h : ℕ) : ℝ :=
  let p := series D σ ξ T Q k (2*h)
  let P := T+Q*k
  exp (-σ*P) * exp (Q*k*p.2) +
    (2 / (2:ℝ)^h) * exp (2*P) * (exp (Q*k*p.2) + exp p.1)

def size (a k : ℕ) (C : ℝ) : ℕ :=
  ⌊Real.sqrt 2 / exp 1 * (2:ℝ)^(((k:ℝ)+a/2)/2) *
    ((k:ℝ) + Real.log k / 2 + C)⌋₊

def bias (a k : ℕ) : ℝ :=
  let K := (k : ℝ) + a/2
  (1 + (a/2 * Real.log 2 + a/K)/(K+1))/2

def pairCount (k : ℕ) : ℝ := (k:ℝ) * (k-1)/2

/-- The finite enumeration estimate. The left side counts candidate fragments on
the explicit product space. The right side contains the tree sum and an error. -/
def Enumeration (a : ℕ) (C D σ : ℝ) : Prop :=
  ∀ (Q : ℝ) (H : ℕ), 0 < Q → 2 < σ*Q/2 → 2+3*Q < H * Real.log 2 →
    ∃ ξ > (0:ℝ), ∀ T > (0:ℝ), ∃ (L₀ L : ℕ) (A B : ℝ) (δ : ℕ → ℝ),
      0 < A ∧ 0 < B ∧ Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ k : ℕ in atTop,
        average (size a k C) k a (H*k) L₀ L ⌈A*k/Real.log k⌉₊
          (bias a k) (T/pairCount k) (Q*k/pairCount k) ≤
          δ k + B * exp (2*k) * rootTerms D σ ξ T Q k (H*k)

/-- Iterated natural logarithms in the quantitative estimate. -/
def log₂ (k : ℕ) : ℝ := Real.log (Real.log k)
def log₃ (k : ℕ) : ℝ := Real.log (log₂ k)
def log₄ (k : ℕ) : ℝ := Real.log (log₃ k)

def loadRate (k : ℕ) : ℝ := log₃ k - 3 * log₄ k
def scale (k : ℕ) : ℝ := exp (loadRate k)
def gCut (k : ℕ) : ℝ := 256 * (loadRate k + 1) * scale k
def gH (k : ℕ) : ℕ := ⌈512 * scale k⌉₊

def offset (a : ℕ) : ℝ :=
  Real.log (2 * Real.pi) / 2 - 2 + a/2 -
    ((a:ℝ)/2)^2 * (Real.log 2 * (2 - Real.log 2) / 4)

def gSize (a k : ℕ) : ℕ := size a k (Real.log (loadRate k) + offset a)

def gTerms (k : ℕ) : ℝ :=
  exp (2*k) * rootTerms (10*(loadRate k+1)) (1/(8*scale k)) (1/scale k^4)
    (gCut k) (64*scale k) k (gH k*k)

/-- Finite enumeration estimate with varying intensity. The test thresholds
depend on the clique order. The scan parameters and majorant are explicit. -/
def GrowthEnumeration (a : ℕ) : Prop :=
  ∃ (L₀ L r : ℕ → ℕ) (δ : ℕ → ℝ), Tendsto δ atTop (nhds 0) ∧
    ∀ᶠ k : ℕ in atTop,
      average (gSize a k) k a (gH k*k) (L₀ k) (L k) (r k)
        (bias a k) (gCut k / pairCount k) (64*scale k*k / pairCount k) ≤
        δ k + gTerms k

end RamseyScan
end

open Finset Filter Real RamseyScan

namespace RamseyScanChallenge

/-- The visit rule uses the state just before the tested time. -/
theorem scan_rule {α : Type} (H : Family α) (x : α → Bool) (τ : α → ℕ) (P : ℕ) :
    Run H x τ P (scan H x τ P) := by sorry

/-- Every forbidden set at a cutoff was initially forbidden and unchanged. -/
theorem no_birth {α : Type} (H : Family α) (x : α → Bool) (τ : α → ℕ) (P : ℕ)
    (hτ : Function.Injective τ) (c : Bool) (F : Finset α)
    (hF : F ∈ H c) (hm : Mono (scan H x τ P) c F) :
    Mono x c F ∧ ∀ t ≤ P, Mono (scan H x τ t) c F := by sorry

/-- Any surviving set yields a fragment on fewer than twice the threshold
many nodes. Its tests need the early part of the trajectory only. -/
theorem witness {α : Type} [Fintype α] (H : Family α) (x : α → Bool)
    (τ : α → ℕ) (T P h : ℕ) (c : Bool)
    (hτ : Function.Injective τ) (ht : T ≤ P) (hh : 2 ≤ h)
    (hp : Permanent H τ P)
    (bad : ∃ F ∈ H c, Mono (scan H x τ P) c F) :
    ∃ w : Fragment α, Tests H x τ T P h c (scan H x τ T) w := by sorry

/-- At most this many distinct pairs can be first after deleting up to L points. -/
theorem first_pairs {α : Type} [DecidableEq α] (K : Finset α) (L : ℕ)
    (labels : Finset (Finset α)) (rank : Finset α → ℕ) (hr : Set.InjOn rank labels)
    (h : ∀ e ∈ labels, #e = 2 ∧ ∃ S ⊆ K, #(K \ S) ≤ L ∧ e ⊆ S ∧
      ∀ f ∈ labels, f ⊆ S → rank e ≤ rank f) :
    #labels + 1 ≤ 2^(L+1) := by sorry

/-- Total old-vertex incidences are independent of the exposure order. -/
theorem old_identity {α : Type} [DecidableEq α] (A : Finset α) (F : List (Finset α)) :
    oldVertices A F + #(A ∪ F.toFinset.biUnion id) = #A + (F.map Finset.card).sum := by sorry

/-- Joint avoidance under local independence and small neighbourhood sums. -/
theorem avoidance {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (w : α → ℝ) (E : ι → Finset α) (N : ι → Finset ι)
    (hw : ∀ x, 0 ≤ w x) (ht : mass w univ = 1) (hl : LocalLaw w E N)
    (hs : ∀ i, mass w (E i) ≤ 1/8)
    (hn : ∀ i, ∑ j ∈ N i, mass w (E j) ≤ 1/8) (S : Finset ι) :
    mass w (clear E S) ≤ exp (∑ i ∈ S,
      ((2 * ∑ j ∈ N i, mass w (E i ∩ E j)) - mass w (E i))) := by sorry

/-- Chance of no blocker in the ideal tree. Outer thinning selects unsuccessful
candidates. Inner thinning requires all early pairs to have the correct colour. -/
theorem ideal_unblocked (y T : ℝ) :
    pgf (y * exp T) (1 - pgf (2*T) (1/2)) = exp (-y) := by sorry

/-- An explicit finite enumeration criterion for a colouring avoiding both targets. -/
theorem finite_bound (n k a h L₀ L r : ℕ) (p e l : ℝ)
    (hh : 2 ≤ h) (hp : 0 < p) (hp' : p < 1)
    (he : 0 < e) (hl : 0 < l) (hs : e+l < 1)
    (ha : average n k a h L₀ L r p e l < 1) :
    Avoids n k a := by sorry

/-- A finite-depth invariant for the integral recurrence. -/
theorem moment_bound (D σ ξ T Q u v : ℝ) (k j : ℕ)
    (hd : 0 < D) (hs : 0 < σ) (hx : 0 < ξ) (ht : 0 < T)
    (hq : 0 < Q) (hu : 0 < u) (hv : 0 < v)
    (hv₁ : v ≤ σ/2) (hv₂ : Q*v ≤ ξ/2)
    (hu' : (4*D/σ)*exp (-σ*T/2) + 2*D*Q*k*exp (-ξ*k/2) ≤ u)
    (hv' : 2*D*(exp u-1+exp (-ξ*k)) ≤ v) :
    (series D σ ξ T Q k j).1 ≤ u ∧ (series D σ ξ T Q k j).2 ≤ v := by sorry

/-- The choice of the early cutoff makes the root terms exponentially small. -/
theorem root_decay (D σ ξ Q : ℝ) (H : ℕ)
    (hd : 0 < D) (hs : 0 < σ) (hx : 0 < ξ) (hq : 0 < Q)
    (hq' : 2 < σ*Q/2) (hh : 2+3*Q < H * Real.log 2) :
    ∃ T > (0:ℝ), Tendsto (fun k : ℕ =>
      exp (2*k) * rootTerms D σ ξ T Q k (H*k)) atTop (nhds 0) := by sorry

/-- Conditional on the finite witness count estimate, the desired colourings
exist at the rounded target orders. -/
theorem lower_bound (a : ℕ) (C D σ : ℝ)
    (hd : 0 < D) (hs : 0 < σ) (hen : Enumeration a C D σ) :
    ∀ᶠ k : ℕ in atTop, Avoids (size a k C) k a := by sorry

/-- The normalized lower bound for any sequence of forcing orders.
The estimate on finite configurations is explicit in the hypothesis. -/
theorem diverges (a : ℕ) (R : ℕ → ℕ) (hR : ∀ k, ¬ Avoids (R k) k a)
    (hen : ∀ C : ℝ, ∃ D > (0:ℝ), ∃ σ > (0:ℝ), Enumeration a C D σ) :
    Tendsto (fun k : ℕ => exp 1 * R k / (Real.sqrt 2 * (2:ℝ)^(((k:ℝ)+a/2)/2)) -
      k - Real.log k/2) atTop atTop := by sorry

/-- A polynomial bound for the first pairs when L can grow. -/
theorem first_pairs_quad {α : Type} [DecidableEq α] (K : Finset α) (L : ℕ)
    (labels : Finset (Finset α)) (rank : Finset α → ℕ) (hr : Set.InjOn rank labels)
    (h : ∀ e ∈ labels, #e = 2 ∧ ∃ S ⊆ K, #(K \ S) ≤ L ∧ e ⊆ S ∧
      ∀ f ∈ labels, f ⊆ S → rank e ≤ rank f) :
    #labels ≤ L*(L+1)+1 := by sorry

/-- Growth rates of the intensity, the additive term and the early cutoff. -/
theorem growth_limits :
    Tendsto loadRate atTop atTop ∧
    Tendsto (fun k => Real.log (loadRate k) - log₄ k) atTop (nhds 0) ∧
    Tendsto (fun k => gCut k / log₂ k) atTop (nhds 0) := by sorry

/-- The tree sum tends to zero for the explicit varying parameters. -/
theorem growth_decay : Tendsto gTerms atTop (nhds 0) := by sorry

/-- The conditional avoidance result for a growing intensity. -/
theorem growing_bound (a : ℕ) (hen : GrowthEnumeration a) :
    ∀ᶠ k : ℕ in atTop, Avoids (gSize a k) k a := by sorry

/-- At every fixed gap in the clique orders the extra term is at least
the fourth iterated logarithm plus a constant, up to any fixed loss. -/
theorem growing_offset (a : ℕ) (R : ℕ → ℕ) (hR : ∀ k, ¬ Avoids (R k) k a)
    (hen : GrowthEnumeration a) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, log₄ k + offset a - ε <
      exp 1 * R k / (Real.sqrt 2 * (2:ℝ)^(((k:ℝ)+a/2)/2)) - k - Real.log k/2 := by sorry

end RamseyScanChallenge
