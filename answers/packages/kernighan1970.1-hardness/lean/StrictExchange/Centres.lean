module

public import StrictExchange.Arena

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

def firstIndex : Index V := ⟨0, by have := R.big; omega⟩

def hub (i : Fin k) : Board V k := inr (i, R.firstIndex)

@[simp] theorem at_home (i : Fin k) : home (R.hub i) = i := rfl

theorem anchors_adj {i : Fin k} (a : Anchor V k) (same : a.1 = i)
    (ne : inr a ≠ R.hub i) : R.graph.Adj (R.hub i) (inr a) := by
  refine ⟨same.symm, fun eq => ne ?_⟩
  exact congrArg inr (Prod.ext same eq.symm)

theorem initial_spoke (i : Fin k) (v : V) : R.graph.Adj (R.hub i) (inl (i,v)) :=
  Or.inl ⟨rfl, by simp [firstIndex]⟩

theorem forward_spoke (u : Player V k) (good : R.eligible u) :
    R.graph.Adj (R.hub (advance k u.1)) (inl u) :=
  Or.inr ⟨rfl, (R.border_pos u).mpr good⟩

theorem initial_hubs : Hubs R.graph home := by
  refine fun i => ⟨R.hub i, rfl, fun w he ne => ?_⟩
  rcases w with ⟨j,v⟩|a
  · change j = i at he
    subst j
    exact R.initial_spoke i v
  · exact R.anchors_adj a he ne

theorem route_hubs (S : Finset V) : Hubs R.graph (R.route S) := by
  refine fun i => ⟨R.hub i, rfl, fun w he ne => ?_⟩
  rcases w with ⟨j,v⟩|a
  · rw [← he, route]
    split
    next picked =>
      apply R.forward_spoke (j,v)
      by_cases e : j = R.root
      · exact .inl e
      · exact .inr (by simpa [pick, e] using picked)
    next => exact R.initial_spoke j v
  · exact R.anchors_adj a he ne

/-- The first anchor dominates its block in both assignments.
    The marked movers join consecutive hubs. See `lem:centres`. -/
theorem centres :
    R.graph.Connected ∧ Hubs R.graph home ∧ ∀ S, Hubs R.graph (R.route S) := by
  refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable R.graph).mpr ?_, R.initial_hubs, R.route_hubs⟩
  refine ⟨R.hub R.root, fun v => ?_⟩
  have reach (i : Fin k) : R.graph.Reachable (R.hub R.root) (R.hub i) := by
    refine cycle_all (P := fun j => R.graph.Reachable (R.hub R.root) (R.hub j))
      ?_ R.root (SimpleGraph.Reachable.refl _) i
    intro j path
    have e := R.initial_spoke j R.mark
    have f := R.forward_spoke (j,R.mark) (.inr R.marked)
    exact path.trans (e.reachable.trans f.symm.reachable)
  have a := reach (home v)
  by_cases eq : v = R.hub (home v)
  · exact a.trans (by exact eq.symm ▸ SimpleGraph.Reachable.refl _)
  refine a.trans (SimpleGraph.Adj.reachable ?_)
  rcases v with ⟨i,v⟩|b
  · exact R.initial_spoke _ _
  · exact R.anchors_adj _ rfl eq

end Design

end StrictExchange
end
