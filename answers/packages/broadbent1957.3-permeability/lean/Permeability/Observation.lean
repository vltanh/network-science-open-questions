module

public import Permeability.Defs
public import Mathlib.Data.Set.Finite.Lattice

public section

open Relation
namespace Permeability

variable {V : Type*} {x : V} {root : V → V} {r : V → ℕ} {R H : V → V → Prop}

/-- Distances to the observer remain unchanged. -/
theorem metric (h : Fringe x root r R H) (d : MetricFrom R x r) :
    MetricFrom (addRoutes R H) x r := by
  refine ⟨d.1, ?_, ?_⟩
  · rintro u v (a | a)
    · exact d.2.1 u v a
    · exact (h.terminal u v a v (h.local_edge u v a).symm).trans (Nat.le_succ _)
  · intro y
    have lift : ∀ {k v}, Reaches R x k v → Reaches (addRoutes R H) x k v := by
      intro k v w
      induction w with
      | here => exact .here
      | step _ e ih => exact .step ih (.inl e)
    exact lift (d.2.2 y)

theorem metric_minimal (d : MetricFrom R x r) {k : ℕ} {y : V}
    (w : Reaches R x k y) : r y ≤ k := by
  induction w with
  | here => exact le_of_eq d.1
  | step _ e ih => exact (d.2.1 _ _ e).trans (Nat.succ_le_succ ih)

private theorem base_reached (h : Fringe x root r R H) {y : V}
    (p : ReflTransGen R x y) (a : root x ≠ root y ∨ x = root x) :
    ReflTransGen R x (root y) := by
  induction p with
  | refl =>
    rw [← a.resolve_left (by simp)]
  | @tail u v q e ih =>
    by_cases c : root u = root v
    · rw [← c]
      exact ih (by rwa [c])
    · rw [← (h.crossing u v e c).2]
      exact q.tail e

/-- Each additional reachable vertex lies in a cell whose base and some
vertex of maximum radius in that cell were already reachable. -/
theorem confinement (h : Fringe x root r R H) {y : V}
    (p : ReflTransGen (addRoutes R H) x y) :
    ReflTransGen R x y ∨
      (ReflTransGen R x (root y) ∧
        ∃ t, ReflTransGen R x t ∧ root t = root y ∧
          ∀ z, root z = root y → r z ≤ r t) := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail u v _ e ih =>
    rcases ih with a | ⟨b, t, w, rt, mx⟩
    · rcases e with e | e
      · exact Or.inl (a.tail e)
      · right
        rw [← h.local_edge u v e]
        exact ⟨base_reached h a (h.external u v e), u, a, rfl, h.terminal u v e⟩
    · by_cases c : root u = root v
      · right
        rw [← c]
        exact ⟨b, t, w, rt, mx⟩
      · have f := e.resolve_right (fun e' ↦ c (h.local_edge u v e'))
        rw [← (h.crossing u v f c).1] at b
        exact Or.inl (b.tail f)

theorem intermediate (o : r x = 0) (b : ∀ u v, R u v → r v ≤ r u + 1)
    {y : V} (p : ReflTransGen R x y) (n : ℕ) (hn : n ≤ r y) : Hits R x r n := by
  induction p with
  | refl => exact ⟨x, .refl, by omega⟩
  | @tail u v q e ih =>
    by_cases k : n ≤ r u
    · exact ih k
    · have := b u v e
      exact ⟨v, q.tail e, by omega⟩

theorem same_hits (h : Fringe x root r R H) (o : r x = 0)
    (b : ∀ u v, R u v → r v ≤ r u + 1) (n : ℕ) :
    Hits (addRoutes R H) x r n ↔ Hits R x r n := by
  constructor
  · rintro ⟨y, p, rfl⟩
    rcases confinement h p with w | ⟨_, t, q, _, mt⟩
    · exact ⟨y, w, rfl⟩
    · exact intermediate o b q (r y) (mt y rfl)
  · rintro ⟨y, p, a⟩
    exact ⟨y, ReflTransGen.mono (fun _ _ e ↦ Or.inl e) _ _ p, a⟩

theorem same_finiteness (h : Fringe x root r R H)
    (fin : ∀ u, {v | root v = root u}.Finite) :
    (Wet (addRoutes R H) x).Finite ↔ (Wet R x).Finite := by
  constructor
  · intro w
    exact w.subset fun _ p ↦ ReflTransGen.mono (fun _ _ e ↦ Or.inl e) _ _ p
  · intro w
    apply (w.biUnion (t := fun u ↦ {v | root v = root u}) (fun u _ ↦ fin u)).subset
    intro v p
    apply Set.mem_iUnion₂.mpr
    rcases confinement h p with q | ⟨_, t, a, b, _⟩
    · exact ⟨v, q, rfl⟩
    · exact ⟨t, a, b.symm⟩

end Permeability
