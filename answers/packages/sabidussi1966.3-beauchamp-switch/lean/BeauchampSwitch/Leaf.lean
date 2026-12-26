module

public import BeauchampSwitch.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

open SimpleGraph Finset

namespace BeauchampSwitch

variable {V : Type*} {G H : SimpleGraph V} {x w z v : V}

/-- Collapsing a leaf onto its neighbor shortens walks or keeps their length. -/
private theorem collapse (hc : G.Connected) (hz : Leaf G z w)
    (keep : ∀ u v, G.Adj u v → u ≠ z → v ≠ z → H.Adj u v)
    {a b : V} (ha : a ≠ z) (hb : b ≠ z) :
    H.Reachable a b ∧ H.dist a b ≤ G.dist a b := by
  classical
  let f (v : V) := if v = z then w else v
  have map_edge {u v : V} (adj : G.Adj u v) : f u = f v ∨ H.Adj (f u) (f v) := by
    by_cases eq : u = z
    · subst u
      simp [f, hz.2 v adj]
    by_cases eq' : v = z
    · subst v
      simp [f, hz.2 u adj.symm]
    simpa [f, eq, eq'] using Or.inr (a := u = v) (keep u v adj eq eq')
  have bound {u v : V} (p : G.Walk u v) :
      H.Reachable (f u) (f v) ∧ H.dist (f u) (f v) ≤ p.length := by
    induction p with
    | nil => exact ⟨.refl _, by simp⟩
    | @cons u v t uv q ih =>
      rw [Walk.length_cons]
      rcases map_edge uv with e | e
      · rw [e]
        exact ⟨ih.1, le_trans ih.2 (Nat.le_succ _)⟩
      · have tri := e.reachable.dist_triangle_left (f t)
        have := ih.2
        rw [dist_eq_one_iff_adj.mpr e] at tri
        exact ⟨e.reachable.trans ih.1, by omega⟩
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  simpa [f, ha, hb, hp] using bound p

theorem move_leaf (hz : Leaf G z w) (h : x ≠ z) : Leaf (move G z w x) z x := by
  constructor
  · exact (sup_adj ..).2 (.inr ((edge_adj ..).2 ⟨.inl ⟨rfl, rfl⟩, h.symm⟩))
  intro v a
  rw [move, sup_adj, sdiff_adj, edge_adj z x] at a
  rcases a with ⟨old, kept⟩ | ⟨(⟨_, e⟩ | ⟨e, _⟩), _⟩
  · exact (kept ((edge_adj ..).2 ⟨.inl ⟨rfl, hz.2 v old⟩, old.ne⟩)).elim
  · exact e
  · exact (h e.symm).elim

theorem stationary (hc : G.Connected) (hz : Leaf G z w) (h : x ≠ z) :
    (move G z w x).Connected ∧ ∀ a b, a ≠ z → b ≠ z →
      (move G z w x).dist a b = G.dist a b := by
  let H := move G z w x
  have keep (u v : V) (uv : G.Adj u v) (uz : u ≠ z) (vz : v ≠ z) : H.Adj u v := by
    apply (sup_adj ..).2
    left
    exact (sdiff_adj ..).2 ⟨uv, by simp [edge_adj, uz, vz]⟩
  have leaf := move_leaf hz h
  have con : H.Connected := by
    apply (connected_iff_exists_forall_reachable _).2
    refine ⟨x, fun v ↦ ?_⟩
    by_cases e : v = z
    · subst v
      exact leaf.1.symm.reachable
    exact (collapse hc hz keep h e).1
  have back (u v : V) (uv : H.Adj u v) (uz : u ≠ z) (vz : v ≠ z) : G.Adj u v := by
    unfold H move at uv
    rw [sup_adj, sdiff_adj] at uv
    rcases uv with a | a
    · exact a.1
    · simp [edge_adj, uz, vz] at a
  exact ⟨con, fun _ _ a b ↦ le_antisymm (collapse hc hz keep a b).2
    (collapse con leaf back a b).2⟩

theorem leaf_dist (hc : G.Connected) (hz : Leaf G z w) (hv : v ≠ z) :
    G.dist v z = G.dist v w + 1 := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist z v
  obtain ⟨u, zu, q, rfl⟩ := p.exists_eq_cons_of_ne hv.symm
  obtain rfl := hz.2 u zu
  have lo := dist_le q
  have hi := zu.reachable.dist_triangle_left v
  rw [dist_eq_one_iff_adj.mpr zu] at hi
  rw [Walk.length_cons] at hp
  rw [dist_comm (u := v) (v := z), dist_comm (u := v) (v := u)]
  omega

variable [Fintype V]

theorem leaf_score (hc : G.Connected) (hz : Leaf G z w) :
    score G z = score G w + Fintype.card V - 2 := by
  classical
  have step (v : V) : (G.dist z v : ℚ) = G.dist w v + 1 - (if v = z then (2 : ℚ) else 0) := by
    by_cases e : v = z
    · subst v
      simp [dist_eq_one_iff_adj.mpr hz.1.symm]
      norm_num
    rw [dist_comm, dist_comm (u := w), leaf_dist hc hz e]
    simp [e]
  unfold score
  simp_rw [step]
  rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq']
  simp

theorem leaf_formula (hc : G.Connected) (hz : Leaf G z w) (h : x ≠ z) :
    (move G z w x).Connected ∧ Leaf (move G z w x) z x ∧
    score (move G z w x) z = score G x + Fintype.card V - 2 - G.dist x w ∧
    ∀ v, v ≠ z →
      score (move G z w x) v = score G v + G.dist v x - G.dist v w := by
  classical
  let H := move G z w x
  obtain ⟨con, eq⟩ := stationary hc hz h
  have leaf := move_leaf hz h
  have rest (v : V) (hv : v ≠ z) :
      score H v = score G v + G.dist v x - G.dist v w := by
    have step (u : V) : (H.dist v u : ℚ) = G.dist v u +
        (if u = z then (G.dist v x : ℚ) - G.dist v w else 0) := by
      by_cases e : u = z
      · subst u
        rw [leaf_dist con leaf hv, leaf_dist hc hz hv, eq v x hv h, ite_eq_left rfl]
        push_cast
        ring
      simp [H, e, eq v u hv e]
    unfold score
    simp_rw [step]
    rw [sum_add_distrib, sum_ite_eq']
    simp [add_sub_assoc]
  refine ⟨con, leaf, ?_, rest⟩
  rw [leaf_score con leaf, rest x h, dist_self]
  push_cast
  ring

end BeauchampSwitch
