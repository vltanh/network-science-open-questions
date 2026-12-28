module

public import PrefixTransport.Main

public section
open Finset
open PrefixTransport

namespace PrefixTransportChallenge

theorem cumulative (P : Problem) :
    (∃ x, Greedy P x) ∧ ∀ x, Greedy P x ↔ Recurrence P (total x) := by
  exact PrefixTransport.cumulative P

theorem greatest (P : Problem) (x : Table) (hx : Greedy P x) :
    Upper P x ∧ ∀ y, Upper P y → Dominates P x y := by
  exact PrefixTransport.greatest P x hx

theorem nonnegative (P : Problem) (x : Table) (hx : Greedy P x)
    (ha : Supplies P) (hc : Regular P) : Nonnegative P x := by
  exact PrefixTransport.nonnegative P x hx ha hc

theorem feasibility (P : Problem) (x : Table) (hx : Greedy P x)
    (ha : Supplies P) (hc : Regular P) (hb : Balanced P) :
    ((∃ y, Feasible P y) ↔ Feasible P x) ∧
    (Feasible P x ↔ total x P.m P.n = ∑ i ∈ range P.m, P.a i) := by
  exact PrefixTransport.feasibility P x hx ha hc hb

theorem gap (P : Problem) (x y c : Table) (hx : Margins P x) (hy : Margins P y) :
    value P c x - value P c y =
      ∑ i ∈ range P.m, ∑ j ∈ range P.n,
        (c i j + c (i + 1) (j + 1) - c i (j + 1) - c (i + 1) j) *
        (total x (i + 1) (j + 1) - total y (i + 1) (j + 1)) := by
  exact PrefixTransport.gap P x y c hx hy

theorem optimal (P : Problem) (x y c : Table) (hx : Greedy P x)
    (hy : Feasible P y) (hc : Regular P) (hm : Monge P c) :
    Feasible P x ∧ Dominates P x y ∧ value P c y ≤ value P c x := by
  exact PrefixTransport.optimal P x y c hx hy hc hm

theorem largeTest (P : Problem) (x : Table) (K : ℝ) (hx : Greedy P x)
    (hk : Large P K) : Nonnegative P x ↔ Regular P := by
  exact PrefixTransport.largeTest P x K hx hk

end PrefixTransportChallenge
