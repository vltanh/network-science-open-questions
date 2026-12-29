module

public import LateClique.Labels

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {s k n K d t : ℕ} {G : Graph (Fin n)}
  {S T : Finset (Fin n)} {P : EdgeSet k} {F : EdgeSet K}
  {m r : Fin s → ℕ} {E : ∀ i, EdgeSet (m i)} {e : Pieces m r ≃ Fin K}

lemma part_inside (hc : onePiece (adjacency P) univ)
    (a : Labeling P G S) (ht : separated G T)
    {v : Fin n} (hv : v ∈ S) (hv' : v ∈ T) : S ⊆ T := by
  let B := univ.filter fun x => (a.val x).val ∈ T
  have hn : B.Nonempty :=
    ⟨a.val.symm ⟨v,hv⟩,by simp [B,hv']⟩
  have hb : univ ⊆ B := by
    by_contra h
    obtain ⟨x,hx,y,_,hy,hxy⟩ := hc.2 B hn ⟨subset_univ _,h⟩
    have hy' : (a.val y).val ∉ T := fun h' => hy (mem_filter.mpr ⟨mem_univ _,h'⟩)
    exact ht _ (mem_filter.mp hx).2 _ hy' ((a.property x y).mpr hxy)
  intro y hy
  have hh := hb (mem_univ (a.val.symm ⟨y,hy⟩))
  simpa [B] using hh

lemma same_shape (a : Labeling P G S) (b : Labeling F G T) (he : S = T) :
    isomorphic P F := by
  subst T
  refine ⟨a.val.trans b.val.symm,?_⟩
  intro x y
  simp only [Equiv.trans_apply,← b.property,Equiv.apply_symm_apply,a.property]

lemma selected_distinct (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j))
    (A : Packing r E G) {u v : Parts r}
    (h : (chosen A u).val = (chosen A v).val) : u = v := by
  have he : u.1 = v.1 :=
    by_contra fun h' => hi _ _ h' (same_shape (label A u) (label A v) h)
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := v
  change i = j at he
  subst j
  exact congrArg (Sigma.mk i) ((A i).1.injective (Subtype.ext h))

lemma chosen_disjoint (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j))
    (A : Packing r E G) {u v : Parts r} (h : u ≠ v) :
    Disjoint (chosen A u).val (chosen A v).val := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  apply h
  apply selected_distinct hi A
  exact Subset.antisymm
    (part_inside (hc _) (label A u) (chosen A v).property.1 hx hy)
    (part_inside (hc _) (label A v) (chosen A u).property.1 hy hx)

lemma payload_injective (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j))
    (A : Packing r E G) :
    Function.Injective (fun p : Pieces m r => content A p.1 p.2) := by
  rintro ⟨u,x⟩ ⟨v,y⟩ he
  change content A u x = content A v y at he
  by_cases h : u = v
  · subst v
    exact congrArg (Sigma.mk u) ((label A u).val.injective (Subtype.ext he))
  exact (disjoint_left.mp (chosen_disjoint hc hi A h) (label_mem A u x)
    (he.symm ▸ label_mem A v y)).elim

def occurrence (F : EdgeSet K) (f : Fin K ↪ Fin n) (G : Graph (Fin n)) : Prop :=
  (∀ x y, G (f x) (f y) ↔ adjacency F x y) ∧
  ∀ x v, G (f x) v → ∃ y, f y = v

abbrev Occurrences (F : EdgeSet K) (G : Graph (Fin n)) :=
  {f : Fin K ↪ Fin n // occurrence F f G}

def packedMap (e : Pieces m r ≃ Fin K)
    (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j))
    (A : Packing r E G) : Fin K ↪ Fin n :=
  e.symm.toEmbedding.trans ⟨_,payload_injective hc hi A⟩

@[simp] lemma packed_val (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j))
    (A : Packing r E G) (e : Pieces m r ≃ Fin K) (u : Parts r) (x : Fin (m u.1)) :
    packedMap e hc hi A (e ⟨u,x⟩) = content A u x := by
  exact congrArg (fun p : Pieces m r => content A p.1 p.2) (e.symm_apply_apply ⟨u,x⟩)

lemma packed_occurs (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j))
    (he : assembles e E F) (A : Packing r E G) :
    occurrence F (packedMap e hc hi A) G := by
  constructor
  · intro x y
    obtain ⟨⟨u,x⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨v,y⟩,rfl⟩ := e.surjective y
    rw [packed_val,packed_val]
    by_cases h : u = v
    · subst v
      rw [he.1]
      exact (label A u).property _ _
    have hn := (chosen A u).property.1 _ (label_mem A u x) _
      (disjoint_left.mp (chosen_disjoint hc hi A (Ne.symm h)) (label_mem A v y))
    exact iff_of_false hn (he.2 u v h x y)
  intro x v hv
  obtain ⟨⟨u,x⟩,rfl⟩ := e.surjective x
  rw [packed_val] at hv
  have hh : v ∈ (chosen A u).val := by
    by_contra hn
    exact (chosen A u).property.1 _ (label_mem A u x) _ hn hv
  obtain ⟨y,hy⟩ := label_onto A u hh
  exact ⟨e ⟨u,y⟩,(packed_val _ _ _ _ _ _).trans hy⟩

lemma packing_le (hc : ∀ i, onePiece (adjacency (E i)) univ)
    (hi : ∀ i j, i ≠ j → ¬isomorphic (E i) (E j))
    (he : assembles e E F) (G : Graph (Fin n)) :
    Fintype.card (Packing r E G) ≤ Fintype.card (Occurrences F G) := by
  let f (A : Packing r E G) : Occurrences F G := ⟨_,packed_occurs hc hi he A⟩
  apply Fintype.card_le_of_injective f
  intro A B h
  apply packing_ext
  intro u x
  have hh : packedMap e hc hi A = packedMap e hc hi B := congrArg Subtype.val h
  rw [← packed_val hc hi _ e,hh,packed_val]

end LateClique
