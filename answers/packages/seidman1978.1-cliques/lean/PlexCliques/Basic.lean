module

public import PlexCliques.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PlexCliques

variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x : V}

theorem hit_mono (h : A ⊆ B) : hit G A x → hit G B x := by
  rintro ⟨y,hy,e⟩
  exact ⟨y,h hy,e⟩

theorem hit_union : hit G (A ∪ B) x ↔ hit G A x ∨ hit G B x := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact hy.imp (fun a ↦ ⟨y,a,e⟩) (fun b ↦ ⟨y,b,e⟩)
  · exact Or.rec (hit_mono Set.subset_union_left) (hit_mono Set.subset_union_right)

theorem clique_iff : G.IsClique A ↔ ∀ x ∈ A, ¬hit G A x := by
  constructor
  · rintro h x hx ⟨y,hy,e⟩
    exact e.2 (h hx hy e.1)
  · intro h x hx y hy ne
    by_contra miss
    exact h x hx ⟨y,hy,ne,miss⟩

/-- **Lemma 1** (`lem:local`). Membership is the negation of a conflict. -/
theorem local_iff : Maximal G.IsClique A ↔ ∀ x, x ∈ A ↔ ¬hit G A x := by
  constructor
  · intro p x
    refine ⟨(clique_iff.mp p.1) x,fun hx ↦ p.2 (show G.IsClique (insert x A) from ?_)
      (Set.subset_insert x A) (Set.mem_insert x A)⟩
    apply p.1.insert
    intro y hy ne
    by_contra miss
    exact hx ⟨y,hy,ne,miss⟩
  · intro h
    refine ⟨clique_iff.mpr (fun x ↦ (h x).mp),?_⟩
    intro B b ab x hx
    exact (h x).mpr (fun e ↦ clique_iff.mp b x hx (hit_mono ab e))

theorem extend [Fintype V] (h : G.IsClique A) : ∃ C, Maximal G.IsClique C ∧ A ⊆ C := by
  let F : Set (Set V) := {C | G.IsClique C ∧ A ⊆ C}
  obtain ⟨C,⟨ok,sub⟩,m⟩ := F.toFinite.exists_maximal ⟨A,h,Set.Subset.rfl⟩
  exact ⟨C,⟨ok,fun D d cd ↦ m ⟨d,sub.trans cd⟩ cd⟩,sub⟩

theorem degree_iff [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    Plex G (d + 1) ↔ ∀ x, Gᶜ.degree x ≤ d := by
  simp only [Plex, SimpleGraph.degree_compl]
  exact forall_congr' (fun x ↦ by omega)

end PlexCliques
