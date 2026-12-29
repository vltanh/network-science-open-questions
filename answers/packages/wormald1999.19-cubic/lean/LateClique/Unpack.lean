module

public import LateClique.Packing

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {s k n K d t : ℕ} {G : Graph (Fin n)}
  {S T : Finset (Fin n)} {P : EdgeSet k} {F : EdgeSet K}
  {m r : Fin s → ℕ} {E : ∀ i, EdgeSet (m i)} {e : Pieces m r ≃ Fin K}

def sites (f : Fin K ↪ Fin n) := univ.map f

lemma sites_mem (f : Fin K ↪ Fin n) (v : Fin n) :
    v ∈ sites f ↔ ∃ x, f x = v := by simp [sites]

lemma sites_val (f : Fin K ↪ Fin n) (x : Fin K) : f x ∈ sites f :=
  (sites_mem _ _).mpr ⟨x,rfl⟩

def siteLabels (f : Fin K ↪ Fin n) : Fin K ≃ ↥(sites f) :=
  Equiv.ofBijective (fun x => (⟨f x,sites_val f x⟩ : sites f))
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h),
      fun v => by
        obtain ⟨x,hx⟩ := (sites_mem f v.val).mp v.property
        exact ⟨x,Subtype.ext hx⟩⟩

def submap (e : Pieces m r ≃ Fin K) (f : Fin K ↪ Fin n) (u : Parts r) :
    Fin (m u.1) ↪ Fin n where
  toFun x := f (e ⟨u,x⟩)
  inj' _ _ h := eq_of_heq (Sigma.mk.inj (e.injective (f.injective h))).2

lemma submap_equal (e : Pieces m r ≃ Fin K) (f : Fin K ↪ Fin n) {u v : Parts r}
    {x : Fin (m u.1)} {y : Fin (m v.1)}
    (he : submap e f u x = submap e f v y) : u = v :=
  congrArg Sigma.fst (e.injective (f.injective he))

def siteLabelling (he : assembles e E F) (f : Occurrences F G) (u : Parts r) :
    Labeling (E u.1) G (sites (submap e f.val u)) :=
  ⟨siteLabels _,fun x y => (f.property.1 _ _).trans (he.1 u x y)⟩

def subcopy (he : assembles e E F) (f : Occurrences F G) (u : Parts r) :
    Copies (E u.1) G := by
  refine ⟨sites (submap e f.val u),?_,⟨siteLabelling he f u⟩⟩
  intro x hx y hy hxy
  obtain ⟨x,rfl⟩ := (sites_mem _ _).mp hx
  obtain ⟨v,rfl⟩ := f.property.2 (e ⟨u,x⟩) _ hxy
  obtain ⟨⟨v,y⟩,rfl⟩ := e.surjective v
  by_cases h : u = v
  · subst v
    exact hy (sites_val _ y)
  exact he.2 u v h x y ((f.property.1 _ _).mp hxy)

def assigned (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (he : assembles e E F) (f : Occurrences F G) (i : Fin s) :
    Fin (r i) ↪ Copies (E i) G where
  toFun j := subcopy he f ⟨i,j⟩
  inj' := by
    intro j l hh
    obtain ⟨x,_⟩ := (hc i).1
    have h₁ : sites (submap e f.val ⟨i,j⟩) = sites (submap e f.val ⟨i,l⟩) :=
      congrArg Subtype.val hh
    have h₂ := sites_val (submap e f.val ⟨i,j⟩) x
    rw [h₁,sites_mem] at h₂
    obtain ⟨y,hy⟩ := h₂
    exact eq_of_heq (Sigma.mk.inj (submap_equal e f.val hy.symm)).2

def unpack (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (he : assembles e E F) (f : Occurrences F G) : Packing r E G :=
  fun i => ⟨assigned hc he f i, fun j => siteLabelling he f ⟨i,j⟩⟩

lemma occurrences_le (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (he : assembles e E F) (G : Graph (Fin n)) :
    Fintype.card (Occurrences F G) ≤ Fintype.card (Packing r E G) := by
  apply Fintype.card_le_of_injective (unpack hc he)
  intro f g h
  apply Subtype.ext
  apply Function.Embedding.ext
  intro x
  obtain ⟨⟨⟨i,j⟩,x⟩,rfl⟩ := e.surjective x
  exact congrArg (fun A => content A ⟨i,j⟩ x) h

end LateClique
