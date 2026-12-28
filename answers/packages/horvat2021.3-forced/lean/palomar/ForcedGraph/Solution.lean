module

public import ForcedGraph.Main

public section
open Finset
open scoped Classical
open ForcedGraph

namespace ForcedGraphChallenge

theorem ranks (d : ℕ → ℕ) (n h : ℕ) (hn : h ≤ n)
    (ha : ∀ i < h, h ≤ d i) (hb : ∀ i, h ≤ i → i < n → d i ≤ h) :
    EG d n ↔ ∀ j ≤ h, Fits d n h j := by
  exact ForcedGraph.ranks d n h hn ha hb

theorem ends (d : ℕ → ℕ) (n h : ℕ) :
    (∀ j ≤ h, Fits d n h j) ↔
    (∀ j < h, j + 1 = h ∨ d j ≠ d (j+1) → Fits d n h (j+1)) := by
  exact ForcedGraph.ends d n h

theorem improve (d e : ℕ → ℕ) (n h : ℕ)
    (hh : ∀ i < h, e i ≤ d i) (hl : ∀ i, h ≤ i → i < n → d i ≤ e i)
    (hfit : ∀ j ≤ h, Fits d n h j) :
    ∀ j ≤ h, Fits e n h j := by
  exact ForcedGraph.improve d e n h hh hl hfit

theorem capacity {I : Type} (U : Finset I) (d : I → ℕ) (j : ℕ) :
    (∑ i ∈ U, min j (d i)) =
      (∑ i ∈ U.filter (fun i => d i ≤ j), d i) +
      (U.card - (U.filter (fun i => d i ≤ j)).card)*j := by
  exact ForcedGraph.capacity U d j

theorem ordered {I : Type} (U : Finset I) (d : I → ℕ)
    (j k : ℕ) (h : j ≤ k) :
    (U.filter (fun i => d i ≤ j)).card ≤ (U.filter (fun i => d i ≤ k)).card := by
  exact ForcedGraph.ordered U d j k h

theorem bits (c : ℕ) : Nat.clog 2 (c+1) ≤ c := by
  exact ForcedGraph.bits c

theorem choices {I : Type} [Fintype I] (c : I → ℕ) (w : ℕ)
    (h : ∑ i, Nat.clog 2 (c i + 1) ≤ w) :
    Fintype.card ((i : I) → Fin (c i + 1)) ≤ 2^w := by
  exact ForcedGraph.choices c w h

theorem packing (w : ℕ) (u : List ℕ) (h : packed w u) :
    u.length*w ≤ 2*u.sum + w := by
  exact ForcedGraph.packing w u h

theorem separate {V Q : Type}
    (allow : V → Q → Prop) (out : V → Q → V → Prop)
    (test : V → Q → V → Q → Prop) (U S L R : Finset V)
    (hp : ∀ i, i ∈ U ↔ i ∈ S ∨ i ∈ L ∨ i ∈ R)
    (hs : Disjoint S L) (ht : Disjoint S R) (hd : Disjoint L R) :
    (∃ f, Good allow out test U f ∧ Avoid out L R f ∧ Avoid out R L f) ↔
    (∃ s, Good allow out test S s ∧
      (∃ f, Good (narrow allow out test S R s) out test L f) ∧
      (∃ g, Good (narrow allow out test S L s) out test R g)) := by
  exact ForcedGraph.separate allow out test U S L R hp hs ht hd

theorem budget (m : ℕ → ℝ) (k : ℕ) (hn : ∀ i, 0 ≤ m i)
    (hd : ∀ i < k, 3 * m (i+1) ≤ 2 * m i) :
    (∑ i ∈ range (k+1), Real.sqrt (m i)) ≤ 6 * Real.sqrt (m 0) := by
  exact ForcedGraph.budget m k hn hd

end ForcedGraphChallenge
