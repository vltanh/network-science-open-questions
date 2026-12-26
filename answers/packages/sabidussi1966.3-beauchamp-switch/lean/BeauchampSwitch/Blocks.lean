module

public import BeauchampSwitch.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Finset SimpleGraph

namespace BeauchampSwitch.Blocks

variable {k : ℕ}

/-- Each class i has a distinguished vertex and n i further vertices. -/
abbrev Vertex (n : Fin k → ℕ) := (i : Fin k) × Fin (n i + 1)

abbrev Table (k : ℕ) := Fin k → Fin k → ℕ

/-- The diagonal gives distances between distinct vertices of a class. -/
def Valid (d : Table k) : Prop :=
  (∀ i j, d i j = d j i) ∧ (∀ i, d i i = 2) ∧ (∀ i j, 0 < d i j) ∧
  (∀ i j l, d i j = 1 → d i l ≤ 1 + d j l) ∧
  (∀ i j, 1 < d i j → ∃ l, d i l = 1 ∧ d i j = 1 + d l j)

instance (d : Table k) : Decidable (Valid d) := by unfold Valid; infer_instance

variable (n : Fin k → ℕ) {d : Table k}

def root (i : Fin k) : Vertex n := ⟨i, 0⟩

def graph (h : Valid d) : SimpleGraph (Vertex n) where
  Adj a b := d a.1 b.1 = 1
  symm := ⟨fun a b ab ↦ (h.1 b.1 a.1).trans ab⟩
  loopless := ⟨fun a e ↦ by have := h.2.1 a.1; omega⟩

variable {n} (h : Valid d)

private theorem upper (u v : Vertex n) :
    (graph n h).Reachable u v ∧ (graph n h).dist u v ≤ d u.1 v.1 := by
  induction l : d u.1 v.1 using Nat.strong_induction_on generalizing u with
  | ind l ih =>
    by_cases a : d u.1 v.1 = 1
    · have uv : (graph n h).Adj u v := a
      exact ⟨uv.reachable, by rw [dist_eq_one_iff_adj.mpr uv]; omega⟩
    have pos := h.2.2.1 u.1 v.1
    obtain ⟨i, e, r⟩ := h.2.2.2.2 u.1 v.1 (by omega)
    have ui : (graph n h).Adj u (root n i) := e
    obtain ⟨p, hp⟩ := ih (d i v.1) (by omega) (root n i) rfl
    have b := ui.reachable.dist_triangle_left v
    rw [dist_eq_one_iff_adj.mpr ui] at b
    exact ⟨ui.reachable.trans p, by omega⟩

theorem connected (n : Fin k → ℕ) (a : Fin k) : (graph n h).Connected :=
  (connected_iff_exists_forall_reachable _).2 ⟨root n a, fun v ↦ (upper h _ v).1⟩

private theorem lower {u v : Vertex n} (p : (graph n h).Walk u v) :
    u ≠ v → d u.1 v.1 ≤ p.length := by
  induction p with
  | nil => exact fun ne ↦ False.elim (ne rfl)
  | @cons u w v a p ih =>
    intro _
    have e : d u.1 w.1 = 1 := a
    rw [Walk.length_cons]
    by_cases eq : w = v
    · subst v
      omega
    · have step := h.2.2.2.1 u.1 w.1 v.1 e
      have := ih eq
      omega

theorem distance {u v : Vertex n} (ne : u ≠ v) :
    (graph n h).dist u v = d u.1 v.1 := by
  obtain ⟨reach, bound⟩ := upper h u v
  obtain ⟨p, hp⟩ := reach.exists_walk_length_eq_dist
  exact le_antisymm bound (hp ▸ lower h p ne)

def weighted (n : Fin k → ℕ) (f : Fin k → ℚ) : ℚ :=
  ∑ i, (↑(n i + 1) : ℚ) * f i

theorem sum_blocks (n : Fin k → ℕ) (f : Fin k → ℚ) :
    (∑ u : Vertex n, f u.1) = weighted n f := by
  rw [Fintype.sum_sigma]
  simp [weighted]

theorem score_eq (u : Vertex n) :
    score (graph n h) u = weighted n (fun i ↦ d u.1 i) - 2 := by
  have eq (v : Vertex n) :
      ((graph n h).dist u v : ℚ) = (d u.1 v.1 : ℚ) - (if u = v then 2 else 0) := by
    by_cases e : u = v
    · subst v
      simp [h.2.1]
    · simp [distance h e, e]
  unfold score
  simp_rw [eq]
  rw [sum_sub_distrib, ← sum_blocks]
  simp

theorem single {i : Fin k} (small : n i = 0) (v : Vertex n) :
    v = root n i ↔ v.1 = i := by
  constructor
  · rintro rfl
    rfl
  · obtain ⟨j, t⟩ := v
    change j = i → _
    rintro rfl
    have e : t = 0 := Fin.ext (by have := t.isLt; simp; omega)
    subst t
    rfl

def pair (i j a b : Fin k) : Prop := (a = i ∧ b = j) ∨ (a = j ∧ b = i)

instance (i j a b : Fin k) : Decidable (pair i j a b) := by unfold pair; infer_instance

lemma edge_pair {i j : Fin k} (hi : n i = 0) (hj : n j = 0) (ne : i ≠ j)
    (a b : Vertex n) :
    (edge (root n i) (root n j)).Adj a b ↔ pair i j a.1 b.1 := by
  rw [edge_adj, single hi, single hj, single hi, single hj]
  exact and_iff_left_of_imp (by rintro (⟨p,q⟩ | ⟨p,q⟩) rfl <;> grind)

theorem switch_graph {e : Table k} (he : Valid e) {i j l : Fin k}
    (hi : n i = 0) (hj : n j = 0) (hl : n l = 0) (ne : i ≠ j) (jl : j ≠ l)
    (edit : ∀ a b, e a b = 1 ↔ (d a b = 1 ∧ ¬pair j l a b) ∨ pair i j a b) :
    move (graph n h) (root n j) (root n l) (root n i) = graph n he := by
  ext a b
  rw [move, edge_comm (root n j) (root n i), sup_adj, sdiff_adj, edge_pair hi hj ne, edge_pair hj hl jl]
  exact (edit a.1 b.1).symm


/-- Charge each edge to a vertex other than the root by giving it a parent. -/
private theorem parent_tree {V : Type*} [Fintype V] {G : SimpleGraph V} (c : G.Connected)
    (p : V → V) (r : V) (pr : p r = r)
    (dir : ∀ u v, G.Adj u v → p u = v ∨ p v = u) : G.IsTree := by
  classical
  let f (v : V) := s(v, p v)
  have sub : G.edgeSet ⊆ ↑((univ.erase r).image f) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro a
      have uv : G.Adj u v := (mem_edgeSet ..).mp a
      change s(u,v) ∈ (univ.erase r).image f
      rcases dir u v uv with hu | hv
      · have h : u ≠ r := by rintro rfl; exact uv.ne (pr.symm.trans hu)
        exact mem_image.mpr ⟨u, mem_erase.mpr ⟨h, mem_univ _⟩, by simp [f, hu]⟩
      · have h : v ≠ r := by rintro rfl; exact uv.ne.symm (pr.symm.trans hv)
        exact mem_image.mpr ⟨v, mem_erase.mpr ⟨h, mem_univ _⟩, by simp [f, hv]⟩
  have le := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset] at le
  have bd := le.trans card_image_le
  have count := card_erase_add_one (mem_univ r)
  rw [card_univ] at count
  rw [isTree_iff_connected_and_card]
  refine ⟨c, le_antisymm ?_ c.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  omega

theorem tree (p : Fin k → Fin k) (r : Fin k) (pr : p r = r) (small : ∀ i, n (p i) = 0)
    (dir : ∀ i j, d i j = 1 → p i = j ∨ p j = i) : (graph n h).IsTree := by
  refine parent_tree (connected h n r) (fun v ↦ root n (p v.1)) (root n r) ?_ ?_
  · change root n (p r) = _
    rw [pr]
  intro u v uv
  rcases dir _ _ uv with e | e
  · exact .inl ((single (small _) v).mpr e.symm).symm
  · exact .inr ((single (small _) u).mpr e.symm).symm

end BeauchampSwitch.Blocks
