module

public import PlexCliques.Bounded

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PlexCliques

variable {V : Type} {G : SimpleGraph V}

theorem residual_empty (G : SimpleGraph V) : residual G ∅ = Set.univ := by
  ext x
  simp [residual,hit]

theorem contains_universal {A : Set V} (m : Maximal G.IsClique A) {x : V}
    (h : ∀ y, x ≠ y → G.Adj x y) : x ∈ A := by
  apply (local_iff.mp m x).mpr
  rintro ⟨y,_,e⟩
  exact e.2 (h y e.1)

theorem max_nonempty [Nonempty V] {A : Set V} (m : Maximal G.IsClique A) :
    A.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty V›
  by_cases hx : x ∈ A
  · exact ⟨x,hx⟩
  · obtain ⟨y,hy,_⟩ := of_not_not (mt (local_iff.mp m x).mpr hx)
    exact ⟨y,hy⟩

/-- **Corollary 10** (`cor:three`). Completeness of the clique graph of a
    nonempty 3-plex is equivalent to a universal vertex. -/
theorem three {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hg : Plex G 3) :
    (∀ A B, Maximal G.IsClique A → Maximal G.IsClique B → A ≠ B →
      (A ∩ B).Nonempty) ↔ ∃ x, ∀ y, x ≠ y → G.Adj x y := by
  constructor
  · intro complete
    by_contra miss
    have closed : Closed G ∅ := by
      refine ⟨SimpleGraph.isClique_empty,?_⟩
      rw [residual_empty]
      intro x _
      have p : ¬∀ y, x ≠ y → G.Adj x y := fun h ↦ miss ⟨x,h⟩
      obtain ⟨y,e⟩ := not_forall.mp p
      exact ⟨y,Set.mem_univ _,not_imp.mp e⟩
    obtain ⟨C,m,eq⟩ := (threshold (d := 2) (by decide) hg ∅).mpr closed
    have none (x : V) (a : x ∈ C 0) (b : x ∈ C 1) : False := by
      have all : ∀ i, x ∈ C i := Fin.forall_fin_two.mpr ⟨a,b⟩
      exact (eq x).mpr all
    have different : C 0 ≠ C 1 := by
      intro same
      obtain ⟨x,hx⟩ := max_nonempty (m 0)
      exact none x hx (same ▸ hx)
    obtain ⟨x,a,b⟩ := complete _ _ (m 0) (m 1) different
    exact none x a b
  · rintro ⟨x,hx⟩ A B a b _
    exact ⟨x,contains_universal a hx,contains_universal b hx⟩

end PlexCliques
