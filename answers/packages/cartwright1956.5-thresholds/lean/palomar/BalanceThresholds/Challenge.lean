module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation

/-!
# Strength thresholds and structural balance

A state satisfies a subset of a finite set of constraints. The deficit of a
subset is the minimum number of failures there. A chain of nested subsets
has nonnegative widths. Each constraint has strength equal to the total
width of the subsets containing it. The area sums the deficits times the
widths. The optimum uses one state for this sum.

The targets compare these costs, characterize the optimal factor using
single deletions, and give a sharp example with a bounded strength range.
For a network, a label at the source times the edge gain must equal the
label at the target. Signed networks use the group of integer units.
The factor has a spanning forest description and exactness is equivalent
to disjointness of the negative cycles. Fractional cycle packings certify a lower bound
within the observed congestion factor of a forest labelling.
-/

@[expose] public section
open Finset

-- BEGIN SHARED DEFINITIONS
namespace BalanceThresholds

variable {E X : Type} [DecidableEq E]

/-- A state records the constraints it satisfies. -/
def Fits (keep : X → Finset E) (A : Finset E) : Prop :=
  ∃ x, A ⊆ keep x

/-- A maximal feasible subset of a specified restriction. -/
def MaxOn (keep : X → Finset E) (S J : Finset E) : Prop :=
  J ⊆ S ∧ Fits keep J ∧ ∀ x, J ⊆ keep x → S ∩ keep x ⊆ J

/-- If one deletion suffices, every inclusion-minimal repair costs at most k. -/
def Single (keep : X → Finset E) (k : ℕ) : Prop :=
  ∀ (S J : Finset E) (e : E), MaxOn keep S J → Fits keep (S.erase e) → #(S \ J) ≤ k

/-- Mestre's extension condition for the feasible sets. -/
def Extendible (keep : X → Finset E) (k : ℕ) : Prop :=
  ∀ (A B : Finset E) (e : E), A ⊆ B → Fits keep B → e ∉ B → Fits keep (insert e A) →
    ∃ D ⊆ B \ A, #D ≤ k ∧ Fits keep (insert e (B \ D))

/-- All possible profiles of satisfied constraints, even for infinite state spaces. -/
noncomputable def profiles [Fintype E] (keep : X → Finset E) : Finset (Finset E) := by
  classical
  exact univ.filter (fun A => ∃ x, keep x = A)

/-- The sets of constraints surviving a strength threshold form a chain. -/
def Nested (C : Finset (Finset E)) : Prop :=
  ∀ S ∈ C, ∀ T ∈ C, S ⊆ T ∨ T ⊆ S

/-- Total width of the layers containing a constraint. -/
def strength (C : Finset (Finset E)) (width : Finset E → ℝ) (e : E) : ℝ :=
  ∑ S ∈ C, if e ∈ S then width S else 0

/-- Discarded weight at a single state. -/
def loss (keep : X → Finset E) (C : Finset (Finset E)) (width : Finset E → ℝ)
    (x : X) : ℝ :=
  ∑ S ∈ C, width S * #(S \ keep x)

variable [Fintype E] [Nonempty X]

omit [DecidableEq E] in
theorem profiles_nonempty (keep : X → Finset E) : (profiles keep).Nonempty := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨keep x, mem_filter.mpr ⟨mem_univ _, x, rfl⟩⟩

/-- Smallest number of disagreements on the restriction. -/
noncomputable def deficit (keep : X → Finset E) (S : Finset E) : ℕ :=
  ((profiles keep).image (fun A => #(S \ A))).min' ((profiles_nonempty keep).image _)

/-- Integrated minimum disagreement count over the levels. -/
noncomputable def area (keep : X → Finset E) (C : Finset (Finset E)) (width : Finset E → ℝ) : ℝ :=
  ∑ S ∈ C, width S * deficit keep S

/-- Minimum weighted disagreement, using one state at every level. -/
noncomputable def optimum (keep : X → Finset E) (C : Finset (Finset E))
    (width : Finset E → ℝ) : ℝ := by
  classical
  exact ((profiles keep).image (loss id C width)).min' ((profiles_nonempty keep).image _)

/-- Unit cost on S, with a surcharge of r minus one on a proper subset. -/
def surcharge (S : Finset E) (r : ℝ) (T : Finset E) : ℝ :=
  if T = S then 1 else r - 1

/-- Positive support of a strength function. -/
noncomputable def support (w : E → ℝ) : Finset E := univ.filter (fun e => 0 < w e)

/-- Each oriented edge specifies a right multiplier from source to target. -/
structure Network (V E G : Type) where
  src : E → V
  dst : E → V
  gain : E → G

/-- Active blocks using an edge. -/
def load {I : Type} (active : Finset I) (block : I → Finset E) (e : E) : ℕ :=
  #(active.filter fun d => e ∈ block d)

/-- A block receives the reciprocal of the largest load on its edges. -/
noncomputable def mass {I : Type} (active : Finset I) (block : I → Finset E) (d : I) : ℝ :=
  1 / (↑((block d).sup (load active block)) : ℝ)

namespace Network

variable {V G : Type} (N : Network V E G)

/-- Connectivity ignores the orientation used to record a gain. -/
def Linked (J : Finset E) : V → V → Prop :=
  Relation.EqvGen (fun a b => ∃ e ∈ J, N.src e = a ∧ N.dst e = b)

/-- The selected edges span every restriction in the chain. -/
def Prefix (T : Finset E) (C : Finset (Finset E)) : Prop :=
  ∀ S ∈ C, ∀ d ∈ S, N.Linked (T ∩ S) (N.src d) (N.dst d)

/-- The chord together with the forest edges that separate its endpoints. -/
noncomputable def fundamental (T : Finset E) (d : E) : Finset E := by
  classical
  exact insert d (T.filter fun f => ¬ N.Linked (T.erase f) (N.src d) (N.dst d))

variable [Group G]

/-- Edges whose equations hold at the labelling x. -/
noncomputable def satisfied (x : V → G) : Finset E := by
  classical
  exact univ.filter (fun e => x (N.src e) * N.gain e = x (N.dst e))

/-- Edges gained inside the components of J when changing states. -/
noncomputable def recovered (J : Finset E) (x y : V → G) : Finset E := by
  classical
  exact (N.satisfied y \ N.satisfied x).filter (fun d => N.Linked J (N.src d) (N.dst d))

/-- Every change that breaks at most one specified equation of a satisfied
    subsystem can repair at most k previously incompatible internal edges. -/
def LoadBound (k : ℕ) : Prop :=
  ∀ (J : Finset E) (e : E) (x y : V → G), J ⊆ N.satisfied x →
    J.erase e ⊆ N.satisfied y → #(N.recovered J x y) ≤ k

/-- The set spans each component of the underlying network. -/
def Spans (T : Finset E) : Prop :=
  ∀ e, N.Linked T (N.src e) (N.dst e)

/-- An inclusion-minimal set spanning every component. -/
def Forest (T : Finset E) : Prop :=
  N.Spans T ∧ ∀ e ∈ T, ¬ N.Linked (T.erase e) (N.src e) (N.dst e)

/-- On a spanning forest, only repairs created by the change of labels count. -/
def ForestBound (k : ℕ) : Prop :=
  ∀ (T : Finset E) (e : E) (x y : V → G), N.Forest T →
    T ⊆ N.satisfied x → T.erase e ⊆ N.satisfied y →
    #(N.satisfied y \ N.satisfied x) ≤ k

section
variable (M : Network V E ℤˣ)

/-- Chords violated by the forest labels whose endpoints become disconnected
    when e is removed from the forest. -/
noncomputable def negativeThrough (T : Finset E) (e : E) (x : V → ℤˣ) : Finset E := by
  classical
  exact (univ \ M.satisfied x).filter
    (fun d => ¬ M.Linked (T.erase e) (M.src d) (M.dst d))

def CongestionBound (k : ℕ) : Prop :=
  ∀ (T : Finset E) (e : E) (x : V → ℤˣ), M.Forest T → e ∈ T →
    T ⊆ M.satisfied x → #(M.negativeThrough T e x) ≤ k

/-- Replace just the signs of the network. -/
def resign (s : E → ℤˣ) : Network V E ℤˣ := ⟨M.src, M.dst, s⟩

/-- Fundamental cut, including the deleted edge itself. -/
noncomputable def cut (T : Finset E) (e : E) : Finset E := by
  classical
  exact univ.filter (fun d => ¬ M.Linked (T.erase e) (M.src d) (M.dst d))

/-- All fundamental cuts have size at most b. -/
def BondBound (b : ℕ) : Prop :=
  ∀ (T : Finset E) (e : E), M.Forest T → e ∈ T → #(M.cut T e) ≤ b

variable [DecidableEq V]

/-- Incidences at a vertex, counting both ends of a loop. -/
def degree (C : Finset E) (v : V) : ℕ :=
  #(C.filter (fun d => M.src d = v)) + #(C.filter (fun d => M.dst d = v))

/-- An elementary cycle is a nonempty inclusion-minimal even edge set. -/
def Cycle (C : Finset E) : Prop :=
  C.Nonempty ∧ (∀ v, M.degree C v % 2 = 0) ∧
    ∀ A, A ⊂ C → A.Nonempty → ¬ ∀ v, M.degree A v % 2 = 0

def NegativeCycle (C : Finset E) : Prop :=
  M.Cycle C ∧ (∏ e ∈ C, M.gain e) = -1

end
end Network
end BalanceThresholds
-- END SHARED DEFINITIONS

open BalanceThresholds BalanceThresholds.Network

namespace BalanceThresholdsChallenge

variable {E X V G : Type} [DecidableEq E] [Fintype E] {keep : X → Finset E}
  {k : ℕ} {S J : Finset E} {C : Finset (Finset E)} {width : Finset E → ℝ}

theorem single_iff_extendible (hk : 1 ≤ k) :
    Single keep k ↔ Extendible keep k := by sorry

theorem calibration (w : E → ℝ) (pos : ∀ e, 0 ≤ w e) :
    ∃ (C : Finset (Finset E)) (width : Finset E → ℝ), Nested C ∧
      (∀ S ∈ C, S.Nonempty ∧ S ⊆ support w ∧ 0 < width S) ∧
      (∀ e, strength C width e = w e) ∧
      ((support w).Nonempty → support w ∈ C) := by sorry

theorem loss_eq (keep : X → Finset E) (C : Finset (Finset E))
    (width : Finset E → ℝ) (x : X) :
    loss keep C width x = ∑ e ∈ univ \ keep x, strength C width e := by sorry

variable [Nonempty X]

theorem uniform_bound (hk : 1 ≤ k) (h : Single keep k) (chain : Nested C) :
    ∃ x, (∀ S ∈ C, #(S \ keep x) ≤ k * deficit keep S) ∧
    ∀ w : Finset E → ℝ, (∀ S ∈ C, 0 ≤ w S) →
      loss keep C w x ≤ (k : ℝ) * area keep C w := by sorry

theorem factor_bound (hk : 1 ≤ k) (h : Single keep k) (chain : Nested C)
    (hw : ∀ S ∈ C, 0 ≤ width S) :
    area keep C width ≤ optimum keep C width ∧
    optimum keep C width ≤ (k : ℝ) * area keep C width := by sorry

theorem factor_iff {k : ℕ} (hk : 1 ≤ k) :
    (∀ (C : Finset (Finset E)) (w : Finset E → ℝ), Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum keep C w ≤ (k : ℝ) * area keep C w) ↔ Single keep k := by sorry

theorem cap_bound (keep : X → Finset E) (hw : ∀ T ∈ C, 0 ≤ width T)
    (hs : S ∈ C) (largest : ∀ T ∈ C, T ⊆ S)
    (unit : 1 ≤ width S) {R : ℝ} (hr : 0 ≤ R)
    (cap : ∀ e ∈ S, strength C width e ≤ R) :
    optimum keep C width ≤ R * area keep C width := by sorry

theorem sharp (mx : MaxOn keep S J) (ne : J ≠ S) {e : E}
    (hf : Fits keep (S.erase e)) {r : ℝ} (hr : 1 ≤ r) (cap : r ≤ #(S \ J)) :
    Nested {S,J} ∧ (∀ T ∈ ({S,J} : Finset (Finset E)), 0 ≤ surcharge S r T) ∧
    (∀ a, strength {S,J} (surcharge S r) a = if a ∈ J then r else if a ∈ S then 1 else 0) ∧
    area keep {S,J} (surcharge S r) = 1 ∧ optimum keep {S,J} (surcharge S r) = r := by sorry

theorem tight_layer (hk : 1 ≤ k) (h : Single keep k) (chain : Nested C)
    (hw : ∀ T ∈ C, 0 ≤ width T) (hs : S ∈ C) (pos : 0 < width S)
    (tight : optimum keep C width = (k : ℝ) * area keep C width) :
    ∃ J, MaxOn keep S J ∧ #(S \ J) = k * deficit keep S := by sorry

theorem tight_support (hk : 1 ≤ k) (h : Single keep k)
    (mx : MaxOn keep S J) (ne : J ≠ S) (tight : #(S \ J) = k * deficit keep S)
    {r : ℝ} (hr : 1 ≤ r) (cap : r ≤ k) :
    area keep {S,J} (surcharge S r) = deficit keep S ∧
    optimum keep {S,J} (surcharge S r) = r * deficit keep S := by sorry

variable {I : Type}

theorem packed_area (C : Finset (Finset E)) (width : Finset E → ℝ)
    (active : Finset E → Finset I) (block : I → Finset E) (p : Finset E → I → ℝ)
    (hw : ∀ S ∈ C, 0 ≤ width S)
    (inside : ∀ S ∈ C, ∀ i ∈ active S, block i ⊆ S)
    (bad : ∀ S ∈ C, ∀ i ∈ active S, ¬ Fits keep (block i))
    (pos : ∀ S ∈ C, ∀ i ∈ active S, 0 ≤ p S i)
    (cap : ∀ S ∈ C, ∀ e ∈ S, (∑ i ∈ active S, if e ∈ block i then p S i else 0) ≤ 1) :
    (∑ S ∈ C, width S * ∑ i ∈ active S, p S i) ≤ area keep C width := by sorry

end BalanceThresholdsChallenge

namespace BalanceThresholdsChallenge

variable {E V G : Type} [DecidableEq E] [Fintype E] {k : ℕ}

section
variable (N : Network V E G)

variable {C : Finset (Finset E)}

theorem prefix_forest (chain : Nested C) :
    ∃ T, N.Forest T ∧ N.Prefix T C := by sorry

variable [Group G]

theorem weighted_iff_load (hk : 1 ≤ k) :
    (∀ (C : Finset (Finset E)) (w : Finset E → ℝ), Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum N.satisfied C w ≤ (k : ℝ) * area N.satisfied C w) ↔ N.LoadBound k := by sorry

theorem single_iff_forest {k : ℕ} (hk : 1 ≤ k) :
    Single N.satisfied k ↔ N.ForestBound k := by sorry

end

variable (N : Network V E ℤˣ)

variable {T : Finset E} {x : V → ℤˣ} {C : Finset (Finset E)} {width : Finset E → ℝ}

theorem forest_certificate (hk : 1 ≤ k) (tree : N.Forest T) (hx : T ⊆ N.satisfied x)
    (hp : N.Prefix T C) (hw : ∀ S ∈ C, 0 ≤ width S)
    (cap : ∀ S ∈ C, ∀ f ∈ T, #(S ∩ N.negativeThrough T f x) ≤ k) :
    let M := ∑ S ∈ C, width S * ∑ d ∈ S \ N.satisfied x,
      mass (S \ N.satisfied x) (N.fundamental T) d
    M ≤ area N.satisfied C width ∧ area N.satisfied C width ≤ optimum N.satisfied C width ∧
      optimum N.satisfied C width ≤ loss N.satisfied C width x ∧
      loss N.satisfied C width x ≤ (k : ℝ) * M := by sorry

theorem weighted_iff_congestion (hk : 1 ≤ k) :
    (∀ (C : Finset (Finset E)) (w : Finset E → ℝ), Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum N.satisfied C w ≤ (k : ℝ) * area N.satisfied C w) ↔ N.CongestionBound k := by sorry

theorem all_signings {k : ℕ} (hk : 1 ≤ k) :
    (∀ (s : E → ℤˣ) (C : Finset (Finset E)) (w : Finset E → ℝ),
      Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum (N.resign s).satisfied C w ≤ (k : ℝ) * area (N.resign s).satisfied C w) ↔
    N.BondBound (k+1) := by sorry

variable [DecidableEq V] [Fintype V]

theorem exact_iff_cycles :
    (∀ (L : Finset (Finset E)) (w : Finset E → ℝ), Nested L → (∀ S ∈ L, 0 ≤ w S) →
      optimum N.satisfied L w = area N.satisfied L w) ↔
    ∀ A B, N.NegativeCycle A → N.NegativeCycle B → A ≠ B → Disjoint A B := by sorry

end BalanceThresholdsChallenge
