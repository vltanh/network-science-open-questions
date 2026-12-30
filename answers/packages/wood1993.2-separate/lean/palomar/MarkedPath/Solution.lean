module

public import MarkedPath.Reduction

public section
open Finset
open MarkedPath
open scoped Classical

namespace MarkedPathChallenge
open Node

theorem admissible (V : Type) [Fintype V] (H : Core V) :
    Feasible H (test H) ∧ (∑ e, (test H).b e) = 1 ∧ (test H).a U = 1/3 := by
  exact MarkedPath.admissible V H

theorem minimum (V : Type) [Fintype V] (H : Core V) (p : Point V) (h : Feasible H p) :
    1 ≤ ∑ e, p.b e := by
  exact MarkedPath.minimum V H p h

theorem extreme (V : Type) [Fintype V] (H : Core V) (p q : Point V)
    (h : Feasible H p) (k : Feasible H q) (hm : Mid p q (test H)) : p = test H := by
  exact MarkedPath.extreme V H p q h k hm

theorem source (V : Type) (H : Core V) (i : Node V) (F : Family V) (m : Bool)
    (h : hit H i F m) : i = U ∧ F.card = 3 := by
  exact MarkedPath.source V H i F m h

theorem extract (V : Type) (H : Core V) :
    (∃ l, Steps (link H) U l T ∧ (U :: l).Nodup ∧
      ∃ e ∈ used U l, e ∈ marks H) ↔ Through H := by
  exact MarkedPath.extract V H

theorem assemble (V : Type) (H : Core V) (m : Bool) :
    (∃ F, pack H U F ∧ F.card = 3 ∧ price H U F = 0) ∧
    (Through H → ∃ F, hit H U F m) := by
  exact MarkedPath.assemble V H m

theorem reduction (V : Type) (H : Core V) (m : Bool) :
    (∃ i F, hit H i F m) ↔ Through H := by
  exact MarkedPath.reduction V H m

end MarkedPathChallenge
