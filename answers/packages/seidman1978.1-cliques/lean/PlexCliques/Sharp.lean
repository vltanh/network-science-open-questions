module

public import PlexCliques.Sum
public import PlexCliques.Advance
public import PlexCliques.Paths
public import PlexCliques.Triple

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PlexCliques

variable {d : ℕ}

theorem corona_edge (x y : Fin d × Bool) :
    (corona d)ᶜ.Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ (x.2 = true ∧ y.2 = true)) := by
  rw [corona, compl_compl]

theorem center_leaf (x : Fin d) : (corona d)ᶜ.Adj (x,false) (x,true) :=
  (corona_edge _ _).mpr ⟨by simp,Or.inl rfl⟩

theorem corona_plex (d : ℕ) : Plex (corona d) (d + 1) := by
  apply plex_neighbors
  rintro ⟨x,b⟩
  let f : Fin d → Fin d × Bool := fun i ↦ (i, if x = i then !b else true)
  refine ⟨univ.image f,card_image_le.trans (by simp),?_⟩
  rintro ⟨y,c⟩ e
  obtain ⟨ne,u⟩ := (corona_edge _ _).mp e
  refine mem_image.mpr ⟨y,mem_univ _,?_⟩
  by_cases eq : x = y
  · subst y
    cases b <;> cases c <;> simp_all [f]
  · change x = y ∨ (b = true ∧ c = true) at u
    simp [f,eq,(u.resolve_left eq).2]

theorem leaves (d : ℕ) : Maximal (corona d).IsClique {x | x.2 = false} := by
  apply local_iff.mpr
  rintro ⟨x, _ | _⟩
  · refine ⟨?_,fun _ ↦ rfl⟩
    rintro _ ⟨⟨y,b⟩,h,e⟩
    change b = false at h
    rw [corona_edge] at e
    simp [h] at e
  · exact ⟨by simp,fun h ↦ (h ⟨(x,false),rfl,(center_leaf x).symm⟩).elim⟩

theorem centers {A : Set (Fin d × Bool)} (m : Maximal (corona d).IsClique A)
    {x : Fin d} (out : (x,false) ∉ A) : (x,true) ∈ A := by
  obtain ⟨⟨y,b⟩,hb,e⟩ := of_not_not (mt (local_iff.mp m _).mpr out)
  have eq : x = y := by
    have := (corona_edge _ _).mp e
    simpa using this.2
  subst y
  cases b
  · exact (out hb).elim
  · exact hb

/-- **Theorem 11** (`thm:sharp-arity`). Each center must occur and different
    centers must be represented in different rows. -/
theorem sharpArity {d : ℕ} (hd : 2 ≤ d) :
    Plex (corona d) (d + 1) ∧ Realized (corona d) ∅ d ∧
    Maximal (corona d).IsClique {x | x.2 = false} ∧
    ∀ (r : ℕ) (C : Fin r → Set (Fin d × Bool)),
      (∀ i, Maximal (corona d).IsClique (C i)) →
      (∀ x, ¬∀ i, x ∈ C i) →
      d ≤ r ∧ ((∃ i, C i = {x | x.2 = false}) → d < r) := by
  refine ⟨corona_plex d,(threshold hd (corona_plex d) ∅).mpr ?_,leaves d,?_⟩
  · refine ⟨SimpleGraph.isClique_empty,?_⟩
    rw [residual_empty]
    rintro ⟨x, _ | _⟩ _
    · exact ⟨_,Set.mem_univ _,center_leaf x⟩
    · exact ⟨_,Set.mem_univ _,(center_leaf x).symm⟩
  intro r C m h
  choose f miss using fun x : Fin d ↦ not_forall.mp (h (x,false))
  have sel (x : Fin d) : (x,true) ∈ C (f x) := centers (m _) (miss x)
  have inj : Function.Injective f := by
    intro x y e
    by_contra ne
    have yi := sel y
    rw [← e] at yi
    have edge : (corona d)ᶜ.Adj (x,true) (y,true) :=
      (corona_edge _ _).mpr ⟨by simp [ne],Or.inr ⟨rfl,rfl⟩⟩
    exact clique_iff.mp (m _).1 _ (sel x) ⟨_,yi,edge⟩
  have le : d ≤ r := by simpa using Fintype.card_le_of_injective f inj
  refine ⟨le,?_⟩
  rintro ⟨i,eq⟩
  by_contra! ge
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simpa using le_antisymm le ge⟩).2
  obtain ⟨x,rfl⟩ := onto i
  have hx := sel x
  rw [eq] at hx
  exact Bool.noConfusion (show true = false from hx)

end PlexCliques
