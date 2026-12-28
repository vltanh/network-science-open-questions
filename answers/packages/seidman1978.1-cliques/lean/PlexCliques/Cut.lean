module

public import PlexCliques.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PlexCliques

variable {V I : Type} {G : SimpleGraph V} {S A B : Set V} {X : Finset V} {x : V}

theorem selected : mark G A x = 0 ↔ x ∈ A := by
  by_cases h : x ∈ A <;> by_cases e : hit G A x <;> simp [mark,h,e]

theorem waiting : mark G A x = 2 ↔ x ∉ A ∧ ¬hit G A x := by
  by_cases h : x ∈ A <;> by_cases e : hit G A x <;> simp [mark,h,e]

theorem outside (cut : Boundary G S X) (a : A ⊆ S) (u : x ∉ S) :
    (x ∈ A ∪ B ↔ ¬hit G (A ∪ B) x) ↔
    (x ∈ B ↔ ¬hit G B x ∧ ¬∃ y : X, mark G A y = 0 ∧ Gᶜ.Adj x y) := by
  have eq : hit G A x ↔ ∃ y : X, mark G A y = 0 ∧ Gᶜ.Adj x y := by
    constructor
    · rintro ⟨y,v,e⟩
      exact ⟨⟨y,cut.2 y (a v) x u e.symm⟩,selected.mpr v,e⟩
    · rintro ⟨y,v,e⟩
      exact ⟨y,selected.mp v,e⟩
  have xa : x ∉ A := fun h ↦ u (a h)
  rw [Set.mem_union,or_iff_right xa,hit_union,not_or,eq,and_comm]

theorem divide (cut : Boundary G S X) (a : A ⊆ S) (b : B ⊆ Sᶜ)
    (m : Maximal G.IsClique (A ∪ B)) :
    (G.IsClique A ∧ ∀ x ∈ S, x ∉ X → x ∉ A → hit G A x) ∧
    (∀ x : X, (mark G A x = 0 → ¬hit G B x) ∧ (mark G A x = 2 → hit G B x)) ∧
    ∀ x ∉ S, x ∈ B ↔ ¬hit G B x ∧ ¬∃ y : X, mark G A y = 0 ∧ Gᶜ.Adj x y := by
  have p := local_iff.mp m
  refine ⟨⟨SimpleGraph.IsClique.subset Set.subset_union_left m.1,?_⟩,?_,
    fun x hx ↦ (outside cut a hx).mp (p x)⟩
  · intro x hx nx na
    by_contra miss
    have mb : ¬hit G B x := by
      rintro ⟨y,hy,e⟩
      exact nx (cut.2 x hx y (b hy) e)
    exact ((p x).mpr (mt hit_union.mp (not_or.mpr ⟨miss,mb⟩))).elim na
      (fun h ↦ b h hx)
  · intro x
    constructor
    · intro h e
      exact (p x).mp (Or.inl (selected.mp h)) (hit_mono Set.subset_union_right e)
    · intro h
      obtain ⟨na,miss⟩ := waiting.mp h
      by_contra mb
      exact ((p x).mpr (mt hit_union.mp (not_or.mpr ⟨miss,mb⟩))).elim na
        (fun hy ↦ b hy (cut.1 x.property))

theorem glue (cut : Boundary G S X) (a : A ⊆ S) (b : B ⊆ Sᶜ)
    (ok : G.IsClique A) (done : ∀ x ∈ S, x ∉ X → x ∉ A → hit G A x)
    (test : ∀ x : X, (mark G A x = 0 → ¬hit G B x) ∧ (mark G A x = 2 → hit G B x))
    (future : ∀ x ∉ S, x ∈ B ↔ ¬hit G B x ∧ ¬∃ y : X, mark G A y = 0 ∧ Gᶜ.Adj x y) :
    Maximal G.IsClique (A ∪ B) := by
  apply local_iff.mpr
  intro x
  by_cases hx : x ∈ S
  · have xb : x ∉ B := fun h ↦ b h hx
    rw [Set.mem_union,or_iff_left xb,hit_union,not_or]
    constructor
    · intro h
      refine ⟨clique_iff.mp ok x h,?_⟩
      rintro ⟨y,hy,e⟩
      exact (test ⟨x,cut.2 x hx y (b hy) e⟩).1 (selected.mpr h) ⟨y,hy,e⟩
    · rintro ⟨na,nb⟩
      by_contra h
      by_cases u : x ∈ X
      · exact nb ((test ⟨x,u⟩).2 (waiting.mpr ⟨h,na⟩))
      · exact na (done x hx u h)
  · exact (outside cut a hx).mpr (future x hx)

/-- **Theorem 2** (`thm:rectangles`). Every accepted pair belongs to exactly one
    rectangle. The left input determines its boundary labels. -/
theorem rectangles {V I : Type} {G : SimpleGraph V} {S : Set V} {X : Finset V}
    (cut : Boundary G S X) (A B : I → Set V) :
    (Accept G S A B ↔ ∃ σ, Left G S X σ A ∧ Right G S X σ B) ∧
    ∀ σ τ, Left G S X σ A → Left G S X τ A → σ = τ := by
  constructor
  · constructor
    · intro h
      have p (i : I) := divide cut (h i).1 (h i).2.1 (h i).2.2
      exact ⟨fun i x ↦ mark G (A i) x,
        fun i ↦ ⟨(h i).1,(p i).1.1,(p i).1.2,fun _ ↦ rfl⟩,
        fun i ↦ ⟨(h i).2.1,(p i).2⟩⟩
    · rintro ⟨σ,left,right⟩ i
      obtain ⟨a,ok,done,h⟩ := left i
      obtain ⟨b,test,future⟩ := right i
      simp only [h] at test future
      exact ⟨a,b,glue cut a b ok done test future⟩
  · intro σ τ l t
    funext i x
    exact ((l i).2.2.2 x).trans ((t i).2.2.2 x).symm

end PlexCliques
