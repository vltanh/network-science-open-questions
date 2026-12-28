module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Forcible connectedness and rank constraints

The formal results concern graphicality inequalities, monotonicity,
packing choices and splitting a finite system with state-dependent
addresses. The planarity, graph interpretation and algorithmic
running time follow in the manuscript.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ForcedGraph

/-- The Erdős–Gallai inequalities with positions starting at zero. -/
def EG (d : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ j ≤ n, (∑ i ∈ range j, d i) ≤
    j * (j - 1) + ∑ i ∈ Ico j n, min j (d i)

/-- A rank test using the low entries as column capacities. -/
def Fits (d : ℕ → ℕ) (n h j : ℕ) : Prop :=
  (∑ i ∈ range j, d i) ≤ j * (h - 1) + ∑ i ∈ Ico h n, min j (d i)

/-- A greedy cut separates consecutive
blocks only if their combined weight would exceed the limit. -/
def packed (w : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => w < x + y ∧ packed w (y :: t)

/-- Validity on an induced set of positions. Each state selects the
outgoing addresses where a binary constraint is required. -/
def Good {V Q : Type} (allow : V → Q → Prop) (out : V → Q → V → Prop)
    (test : V → Q → V → Q → Prop) (U : Finset V) (f : V → Q) : Prop :=
  ∀ i ∈ U, allow i (f i) ∧ ∀ j ∈ U, out i (f i) j → test i (f i) j (f j)

/-- Forbid an address across the cut and check both directions of
constraints against the assigned separator. -/
def narrow {V Q : Type} (allow : V → Q → Prop) (out : V → Q → V → Prop)
    (test : V → Q → V → Q → Prop) (S T : Finset V) (s : V → Q) (i : V) (q : Q) :=
  allow i q ∧ (∀ j ∈ T, ¬ out i q j) ∧
    ∀ j ∈ S, (out i q j → test i q j (s j)) ∧ (out j (s j) i → test j (s j) i q)

/-- No requested address goes from the left side to the right. -/
def Avoid {V Q : Type} (out : V → Q → V → Prop) (L R : Finset V) (f : V → Q) :=
  ∀ i ∈ L, ∀ j ∈ R, ¬ out i (f i) j

end ForcedGraph

open ForcedGraph

namespace ForcedGraphChallenge

theorem ranks (d : ℕ → ℕ) (n h : ℕ) (hn : h ≤ n)
    (ha : ∀ i < h, h ≤ d i) (hb : ∀ i, h ≤ i → i < n → d i ≤ h) :
    EG d n ↔ ∀ j ≤ h, Fits d n h j := by sorry

theorem ends (d : ℕ → ℕ) (n h : ℕ) :
    (∀ j ≤ h, Fits d n h j) ↔
    (∀ j < h, j + 1 = h ∨ d j ≠ d (j+1) → Fits d n h (j+1)) := by sorry

theorem improve (d e : ℕ → ℕ) (n h : ℕ)
    (hh : ∀ i < h, e i ≤ d i) (hl : ∀ i, h ≤ i → i < n → d i ≤ e i)
    (hfit : ∀ j ≤ h, Fits d n h j) :
    ∀ j ≤ h, Fits e n h j := by sorry

theorem capacity {I : Type} (U : Finset I) (d : I → ℕ) (j : ℕ) :
    (∑ i ∈ U, min j (d i)) =
      (∑ i ∈ U.filter (fun i => d i ≤ j), d i) +
      (U.card - (U.filter (fun i => d i ≤ j)).card)*j := by sorry

theorem ordered {I : Type} (U : Finset I) (d : I → ℕ)
    (j k : ℕ) (h : j ≤ k) :
    (U.filter (fun i => d i ≤ j)).card ≤ (U.filter (fun i => d i ≤ k)).card := by sorry

theorem bits (c : ℕ) : Nat.clog 2 (c+1) ≤ c := by sorry

theorem choices {I : Type} [Fintype I] (c : I → ℕ) (w : ℕ)
    (h : ∑ i, Nat.clog 2 (c i + 1) ≤ w) :
    Fintype.card ((i : I) → Fin (c i + 1)) ≤ 2^w := by sorry

theorem packing (w : ℕ) (u : List ℕ) (h : packed w u) :
    u.length*w ≤ 2*u.sum + w := by sorry

theorem separate {V Q : Type}
    (allow : V → Q → Prop) (out : V → Q → V → Prop)
    (test : V → Q → V → Q → Prop) (U S L R : Finset V)
    (hp : ∀ i, i ∈ U ↔ i ∈ S ∨ i ∈ L ∨ i ∈ R)
    (hs : Disjoint S L) (ht : Disjoint S R) (hd : Disjoint L R) :
    (∃ f, Good allow out test U f ∧ Avoid out L R f ∧ Avoid out R L f) ↔
    (∃ s, Good allow out test S s ∧
      (∃ f, Good (narrow allow out test S R s) out test L f) ∧
      (∃ g, Good (narrow allow out test S L s) out test R g)) := by sorry

theorem budget (m : ℕ → ℝ) (k : ℕ) (hn : ∀ i, 0 ≤ m i)
    (hd : ∀ i < k, 3 * m (i+1) ≤ 2 * m i) :
    (∑ i ∈ range (k+1), Real.sqrt (m i)) ≤ 6 * Real.sqrt (m 0) := by sorry

end ForcedGraphChallenge
