module

public import ExactSwitch.Connected

public section
open Finset
open ExactSwitch

namespace ExactSwitchChallenge

theorem multigraph (a b t : ℕ) (ha : 0 < a) (hb : 0 < b) (ht : 2 ≤ t) :
    Obstruction false (pendant a b t) (chain a b t) := by
  exact ExactSwitch.multigraph a b t ha hb ht

theorem pseudograph (p : ℕ) (hp : 2 ≤ p) :
    Obstruction true (endLoops p) (splitLoops p) := by
  exact ExactSwitch.pseudograph p hp

theorem tightOrder {V : Type} [Fintype V] {G : Graph V} {l : Bool} {k : ℕ}
    (h : Valid l G) (hn : Fintype.card V = k + 2) :
    Exact G k ↔ Missing G ∧ MatchingZeros G := by
  exact ExactSwitch.tightOrder h hn

theorem tightConnected {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V}
    {l : Bool} {k : ℕ} (hn : Fintype.card V = k + 2)
    (g : Valid l G) (h : Valid l H) (eg : Exact G k) (eh : Exact H k)
    (hd : degree G = degree H) (hu : ∀ i, degree G i ≤ k + 1) :
    Walk false k G H := by
  exact ExactSwitch.tightConnected hn g h eg eh hd hu

theorem smallMultigraph {G H : Graph (Fin 3)} (g : Valid false G) (h : Valid false H)
    (eq : degree G = degree H) : G = H := by
  exact ExactSwitch.smallMultigraph g h eq

end ExactSwitchChallenge
