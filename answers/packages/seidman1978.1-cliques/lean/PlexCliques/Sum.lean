module

public import PlexCliques.Cut

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PlexCliques

variable {V I : Type} {G : SimpleGraph V} {S : Set V} {X : Finset V}

theorem trace_split {C : I → Set V} (h : ∀ i, Maximal G.IsClique (C i)) (S : Set V) :
    Accept G S (fun i ↦ C i ∩ S) (fun i ↦ C i ∩ Sᶜ) := by
  intro i
  refine ⟨Set.inter_subset_right,Set.inter_subset_right,?_⟩
  simpa only [← Set.inter_union_distrib_left, Set.union_compl_self,
    Set.inter_univ] using h i

theorem restrict_pair {A B : I → Set V} (h : Accept G S A B) :
    (fun i ↦ (A i ∪ B i) ∩ S) = A ∧ (fun i ↦ (A i ∪ B i) ∩ Sᶜ) = B := by
  constructor
  · ext i x
    exact ⟨fun e ↦ e.1.resolve_right (fun b ↦ (h i).2.1 b e.2),
      fun e ↦ ⟨Or.inl e,(h i).1 e⟩⟩
  · ext i x
    exact ⟨fun e ↦ e.1.resolve_left (fun a ↦ e.2 ((h i).1 a)),
      fun e ↦ ⟨Or.inr e,(h i).2.1 e⟩⟩

/-- **Theorem 3** (`thm:weighted`). Arbitrary side weights in a semiring. -/
theorem weighted {V I R : Type} [Fintype V] [Fintype I] [Semiring R]
    {G : SimpleGraph V} {S : Set V} {X : Finset V}
    (cut : Boundary G S X) (f g : (I → Set V) → R) :
    (∑ C ∈ univ.filter (fun C : I → Set V ↦ ∀ i, Maximal G.IsClique (C i)),
      f (fun i ↦ C i ∩ S) * g (fun i ↦ C i ∩ Sᶜ)) =
    ∑ σ : I → X → Fin 3, (∑ A ∈ univ.filter (Left G S X σ), f A) *
      (∑ B ∈ univ.filter (Right G S X σ), g B) := by
  let T (σ : I → X → Fin 3) :=
    (univ.filter (Left G S X σ)) ×ˢ (univ.filter (Right G S X σ))
  let E := univ.sigma T
  have mem {σ : I → X → Fin 3} {A B : I → Set V} :
      (⟨σ,(A,B)⟩ : Σ _ : I → X → Fin 3, (I → Set V) × (I → Set V)) ∈ E ↔
      Left G S X σ A ∧ Right G S X σ B := by
    simp [E,T]
  let cost (u : Σ _ : I → X → Fin 3, (I → Set V) × (I → Set V)) :=
    f u.2.1 * g u.2.2
  symm
  calc
    _ = ∑ u ∈ E, cost u := by
      rw [sum_sigma]
      apply sum_congr rfl
      intro σ _
      rw [sum_mul_sum]
      exact (sum_product _ _ (fun p ↦ f p.1 * g p.2)).symm
    _ = _ := by
      apply sum_bij (fun u _ i ↦ u.2.1 i ∪ u.2.2 i)
      · rintro ⟨σ,A,B⟩ e
        have a := (rectangles cut A B).1.mpr ⟨σ,mem.mp e⟩
        exact mem_filter.mpr ⟨mem_univ _,fun i ↦ (a i).2.2⟩
      · rintro ⟨σ,A,B⟩ p ⟨τ,C,D⟩ q eq
        obtain ⟨l,r⟩ := restrict_pair ((rectangles cut A B).1.mpr ⟨σ,mem.mp p⟩)
        obtain ⟨u,v⟩ := restrict_pair ((rectangles cut C D).1.mpr ⟨τ,mem.mp q⟩)
        have left : A = C := l.symm.trans
          ((congrArg (fun z : I → Set V ↦ fun i ↦ z i ∩ S) eq).trans u)
        have right : B = D := r.symm.trans
          ((congrArg (fun z : I → Set V ↦ fun i ↦ z i ∩ Sᶜ) eq).trans v)
        subst C D
        have same := (rectangles cut A B).2 σ τ (mem.mp p).1 (mem.mp q).1
        subst τ
        rfl
      · intro C h
        obtain ⟨σ,e⟩ := (rectangles cut _ _).1.mp (trace_split (mem_filter.mp h).2 S)
        refine ⟨⟨σ,_,_⟩,mem.mpr e,?_⟩
        funext i
        exact (Set.inter_union_distrib_left _ _ _).symm.trans
          (by simp)
      · rintro ⟨σ,A,B⟩ p
        obtain ⟨l,r⟩ := restrict_pair ((rectangles cut A B).1.mpr ⟨σ,mem.mp p⟩)
        exact congrArg₂ (· * ·) (congrArg f l.symm) (congrArg g r.symm)

end PlexCliques
