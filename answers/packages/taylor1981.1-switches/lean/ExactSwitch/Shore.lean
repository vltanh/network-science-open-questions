module

public import ExactSwitch.Defs

@[expose] public section
open Finset

namespace ExactSwitch

variable {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V} {l : Bool} {k : ℕ}

omit [DecidableEq V] [Fintype V] in
theorem Shores.ne {A B : Finset V} (s : Shores G A B) {i j : V} (hi : i ∈ A) (hj : j ∈ B) :
    i ≠ j := by
  rintro rfl
  exact disjoint_left.mp s.disj hi hj

omit [DecidableEq V] in
theorem Exact.missing (h : Exact G k) : Missing G := by
  obtain ⟨A, B, s, _⟩ := h.1
  obtain ⟨i, hi⟩ := s.left
  obtain ⟨j, hj⟩ := s.right
  exact ⟨i, j, s.ne hi hj, s.sep i hi j hj⟩

omit [DecidableEq V] [Fintype V] in
theorem MatchingZeros.size (h : MatchingZeros G) (v : Valid l G) {A B : Finset V}
    (s : Shores G A B) : #A + #B ≤ 2 := by
  obtain ⟨x, hx⟩ := s.left
  obtain ⟨y, hy⟩ := s.right
  have a : #A ≤ 1 := card_le_one.mpr fun i hi j hj ↦
    h y i j (s.ne hi hy).symm (s.ne hj hy).symm
      ((v.symm _ _).trans (s.sep _ hi _ hy)) ((v.symm _ _).trans (s.sep _ hj _ hy))
  have b : #B ≤ 1 := card_le_one.mpr fun i hi j hj ↦
    h x i j (s.ne hx hi) (s.ne hx hj) (s.sep _ hx _ hi) (s.sep _ hx _ hj)
  omega

omit [DecidableEq V] in
/-- At order k + 2, the off-diagonal zeros form a nonempty matching exactly
    at connectivity k. `lem:tight` -/
theorem tightOrder (h : Valid l G) (hn : Fintype.card V = k + 2) :
    Exact G k ↔ Missing G ∧ MatchingZeros G := by
  classical
  constructor
  · intro e
    refine ⟨e.missing, ?_⟩
    intro i j t hij hit gj gt
    by_contra hne
    have s : Shores G {i} {j,t} := by
      refine ⟨by simp, by simp, by simp [hij, hit], ?_⟩
      simpa using And.intro gj gt
    have b := e.2 _ _ s
    rw [card_singleton, card_pair hne] at b
    omega
  · rintro ⟨⟨i, j, hij, z⟩, m⟩
    refine ⟨⟨{i}, {j}, ⟨by simp, by simp, by simp [hij], by simpa using z⟩,
      by simp only [card_singleton]; omega⟩, ?_⟩
    intro A B s
    have := m.size h s
    omega

omit [DecidableEq V] in
theorem exactOne (h : Valid l G) {A B : Finset V} (s : Shores G A B)
    (e : #A + #B + 1 = Fintype.card V)
    (conn : ∀ S : V → Prop, (∀ i j, 0 < G i j → (S i ↔ S j)) → ∀ i j, S i ↔ S j) :
    Exact G 1 := by
  classical
  refine ⟨⟨A,B,s,e⟩, ?_⟩
  intro X Y t
  have z := card_union_of_disjoint t.disj
  have ub := card_le_univ (X ∪ Y)
  by_contra! bad
  have cov : X ∪ Y = univ := eq_univ_of_card _ (by omega)
  have both (i : V) : i ∈ X ∨ i ∈ Y := by
    rw [← mem_union, cov]
    exact mem_univ _
  have along (i j : V) (p : 0 < G i j) : i ∈ X ↔ j ∈ X := by
    constructor
    · intro hi
      exact (both j).resolve_right fun hj ↦ (ne_of_gt p) (t.sep _ hi _ hj)
    · intro hj
      exact (both i).resolve_right fun hi ↦ (ne_of_gt p) ((h.symm i j).trans (t.sep _ hj _ hi))
  obtain ⟨i, hi⟩ := t.left
  obtain ⟨j, hj⟩ := t.right
  exact disjoint_left.mp t.disj ((conn (· ∈ X) along i j).mp hi) hj

end ExactSwitch
