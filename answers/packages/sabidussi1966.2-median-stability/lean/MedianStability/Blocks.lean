module

public import MedianStability.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Finset SimpleGraph

namespace MedianStability.Blocks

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

def weighted (n : Fin k → ℕ) (f : Fin k → ℤ) : ℤ :=
  ∑ i, (↑(n i + 1) : ℤ) * f i

theorem sum_blocks (n : Fin k → ℕ) (f : Fin k → ℤ) :
    (∑ u : Vertex n, f u.1) = weighted n f := by
  rw [Fintype.sum_sigma]
  simp [weighted]

theorem total_eq (u : Vertex n) :
    total (graph n h) u = weighted n (fun i ↦ d u.1 i) - 2 := by
  have eq (v : Vertex n) :
      ((graph n h).dist u v : ℤ) = (d u.1 v.1 : ℤ) - (if u = v then 2 else 0) := by
    by_cases e : u = v
    · subst v
      simp [h.2.1]
    · simp [distance h e, e]
  unfold total
  simp_rw [eq]
  rw [sum_sub_distrib, ← sum_blocks]
  simp

def vote (d : Table k) (x y i : Fin k) : ℤ :=
  max (-1) (min 1 ((d y i : ℤ) - d x i))

/-- Corrections at the two candidates cancel because the table is symmetric. -/
theorem margin_eq (u v : Vertex n) (ne : u ≠ v) :
    margin (graph n h) u v 1 = weighted n (vote d u.1 v.1) := by
  let c := 1 - vote d u.1 v.1 u.1
  have eq (a : Vertex n) :
      max (-(1 : ℕ) : ℤ)
        (min (1 : ℕ) (((graph n h).dist v a : ℤ) - (graph n h).dist u a)) =
      vote d u.1 v.1 a.1 + (if u = a then c else 0) - (if v = a then c else 0) := by
    by_cases e : u = a
    · subst a
      rw [distance h ne.symm, dist_self, ite_eq_left rfl, ite_eq_right ne.symm]
      have := h.2.2.1 v.1 u.1
      unfold c
      omega
    by_cases f : v = a
    · subst a
      rw [distance h ne, dist_self, ite_eq_right ne, ite_eq_left rfl]
      have := h.2.2.1 u.1 v.1
      unfold c vote
      rw [h.2.1, h.2.1, h.1 v.1 u.1]
      omega
    rw [distance h e, distance h f, ite_eq_right e, ite_eq_right f]
    simp [vote]
  unfold margin
  simp_rw [eq]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_blocks]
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

theorem add_graph {e : Table k} (he : Valid e) {i j : Fin k}
    (hi : n i = 0) (hj : n j = 0) (ne : i ≠ j)
    (edit : ∀ a b, e a b = 1 ↔ d a b = 1 ∨ pair i j a b) :
    graph n h ⊔ edge (root n i) (root n j) = graph n he := by
  ext a b
  rw [sup_adj, edge_pair hi hj ne]
  exact (edit a.1 b.1).symm

theorem switch_graph {e : Table k} (he : Valid e) {i j l : Fin k}
    (hi : n i = 0) (hj : n j = 0) (hl : n l = 0) (ne : i ≠ j) (jl : j ≠ l)
    (edit : ∀ a b, e a b = 1 ↔ (d a b = 1 ∧ ¬pair j l a b) ∨ pair i j a b) :
    switch (graph n h) (root n i) (root n j) (root n l) = graph n he := by
  ext a b
  rw [switch, sup_adj, sdiff_adj, edge_pair hi hj ne, edge_pair hj hl jl]
  exact (edit a.1 b.1).symm

end MedianStability.Blocks
