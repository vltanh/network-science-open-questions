module

public import LateClique.MomentDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {s k n K d t : ℕ} {G : Graph (Fin n)}
  {S T : Finset (Fin n)} {P : EdgeSet k} {F : EdgeSet K}
  {m r : Fin s → ℕ} {E : ∀ i, EdgeSet (m i)} {e : Pieces m r ≃ Fin K}

lemma aut_pos (P : EdgeSet k) : 0 < Fintype.card (AutoGroup P) :=
  Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl _,fun _ _ => Iff.rfl⟩⟩

lemma automorphismFactor_pos (r : Fin s → ℕ) (E : ∀ i, EdgeSet (m i)) :
    0 < automorphismFactor r E :=
  prod_pos fun i _ => pow_pos (aut_pos (E i)) _

def labelEquiv (a : Labeling P G S) : AutoGroup P ≃ Labeling P G S where
  toFun f := ⟨f.val.trans a.val,fun x y => (a.property _ _).trans (f.property x y)⟩
  invFun g := ⟨g.val.trans a.val.symm,fun x y => by
    simp only [Equiv.trans_apply,← a.property,Equiv.apply_symm_apply,g.property]⟩
  left_inv f := by ext; simp
  right_inv f := by ext; simp

lemma labeling_card (u : Copies P G) :
    Fintype.card (Labeling P G u.val) = Fintype.card (AutoGroup P) :=
  (Fintype.card_congr (labelEquiv u.property.2.some)).symm

abbrev Batch (P : EdgeSet k) (G : Graph (Fin n)) (t : ℕ) :=
  Σ f : Fin t ↪ Copies P G, ∀ j, Labeling P G (f j).val

lemma batch_card (P : EdgeSet k) (G : Graph (Fin n)) (t : ℕ) :
    Fintype.card (Batch P G t) =
      (Fintype.card (Copies P G)).descFactorial t * Fintype.card (AutoGroup P)^t := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_pi,labeling_card,prod_const,card_univ,Fintype.card_fin,
    sum_const,smul_eq_mul,Fintype.card_embedding_eq]

abbrev Packing (r : Fin s → ℕ) (E : ∀ i, EdgeSet (m i)) (G : Graph (Fin n)) :=
  ∀ i : Fin s, Batch (E i) G (r i)

lemma packing_card (r : Fin s → ℕ) (E : ∀ i, EdgeSet (m i)) (G : Graph (Fin n)) :
    Fintype.card (Packing r E G) = orderedCopies r E G * automorphismFactor r E := by
  simp only [Packing,Fintype.card_pi,batch_card,prod_mul_distrib,orderedCopies,automorphismFactor]

def chosen (A : Packing r E G) (u : Parts r) : Copies (E u.1) G := (A u.1).1 u.2

def label (A : Packing r E G) (u : Parts r) : Labeling (E u.1) G (chosen A u).val :=
  (A u.1).2 u.2

def content (A : Packing r E G) (u : Parts r) (x : Fin (m u.1)) :=
  ((label A u).val x).val

lemma label_mem (A : Packing r E G) (u : Parts r) (x : Fin (m u.1)) :
    content A u x ∈ (chosen A u).val := ((label A u).val x).property

lemma label_onto (A : Packing r E G) (u : Parts r) {v : Fin n}
    (hv : v ∈ (chosen A u).val) : ∃ x, content A u x = v :=
  ⟨(label A u).val.symm ⟨v,hv⟩,congrArg Subtype.val ((label A u).val.apply_symm_apply _)⟩

lemma batch_ext {a b : Batch P G t}
    (h : ∀ j x, ((a.2 j).val x).val = ((b.2 j).val x).val) : a = b := by
  obtain ⟨f,u⟩ := a
  obtain ⟨g,v⟩ := b
  change ∀ j x, ((u j).val x).val = ((v j).val x).val at h
  have he : f = g := by
    apply Function.Embedding.ext
    intro j
    apply Subtype.ext
    ext w
    constructor
    · intro hw
      let x := (u j).val.symm ⟨w,hw⟩
      have hx : ((v j).val x).val = w :=
        (h j x).symm.trans (congrArg Subtype.val ((u j).val.apply_symm_apply _))
      exact hx ▸ ((v j).val x).property
    intro hw
    let x := (v j).val.symm ⟨w,hw⟩
    have hx : ((u j).val x).val = w :=
      (h j x).trans (congrArg Subtype.val ((v j).val.apply_symm_apply _))
    exact hx ▸ ((u j).val x).property
  subst g
  have huv : u = v := by
    funext j
    exact Subtype.ext (Equiv.ext fun x => Subtype.ext (h j x))
  rw [huv]

lemma packing_ext {A B : Packing r E G} (h : ∀ u x, content A u x = content B u x) :
    A = B := by
  funext i
  exact batch_ext fun j x => h ⟨i,j⟩ x

end LateClique
