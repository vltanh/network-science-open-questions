module

public import CliqueSubdivisions.Pivotal

/-! Exact conditional uniformity on the labelled core vertex set. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {G H F : SimpleGraph (Fin n)} {S : Finset (Fin n)} {m : ℕ}


private def replaceInside (G H : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj x y := if x ∈ S ∧ y ∈ S then H.Adj x y else G.Adj x y
  symm := by
    constructor
    intro x y
    by_cases h : x ∈ S ∧ y ∈ S
    · simp only [h]
      exact SimpleGraph.Adj.symm
    · have h' : ¬(y ∈ S ∧ x ∈ S) := fun ht => h ht.symm
      simp only [h,h',↓reduceIte]
      exact SimpleGraph.Adj.symm
  loopless := by
    constructor
    intro x
    split <;> exact fun h => h.ne rfl

private theorem replace_inside (x y : Fin n) (h : x ∈ S ∧ y ∈ S) :
    (replaceInside G H S).Adj x y ↔ H.Adj x y := by
  simp [replaceInside,h.1,h.2]

private theorem replace_outside (x y : Fin n) (h : ¬(x ∈ S ∧ y ∈ S)) :
    (replaceInside G H S).Adj x y ↔ G.Adj x y := by
  simp only [replaceInside,h,↓reduceIte]

private theorem twice_congr (h : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj x y) :
    twice G S = twice H S := by
  unfold twice
  congr 1
  apply filter_congr
  intro p hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  exact h _ hx _ hy

private def external (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  (((univ ×ˢ univ).filter fun p => G.Adj p.1 p.2).filter
    fun p => ¬ (p.1 ∈ S ∧ p.2 ∈ S)).card

private theorem twice_split (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    twice G S + external G S = twice G univ := by
  let T := (univ ×ˢ univ).filter fun p => G.Adj p.1 p.2
  have he : T.filter (fun p => p.1 ∈ S ∧ p.2 ∈ S) =
      (S ×ˢ S).filter fun p => G.Adj p.1 p.2 := by
    ext p
    simp [T,and_comm]
  unfold twice external
  have h := card_filter_add_card_filter_not (s:=T) (fun p => p.1 ∈ S ∧ p.2 ∈ S)
  rw [he] at h
  exact h

private theorem external_same (G H : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    external (replaceInside G H S) S = external G S := by
  unfold external
  congr 1
  ext p
  by_cases h : p.1 ∈ S ∧ p.2 ∈ S
  · simp [h.1,h.2]
  · simp only [mem_filter,replace_outside _ _ h]

private theorem replace_family (hg : G ∈ coreGraphs H S m) (hf : Thick F S)
    (he : twice H S = twice F S) : replaceInside G F S ∈ coreGraphs F S m := by
  obtain ⟨hm,hc,ha⟩ := (mem_filter.mp hg).2
  have hr : ∀ x ∈ S, ∀ y ∈ S, (replaceInside G F S).Adj x y ↔ F.Adj x y :=
    fun x hx y hy => replace_inside x y ⟨hx,hy⟩
  refine mem_filter.mpr ⟨mem_univ _,?_,?_,hr⟩
  · rw [← twice_split _ S,external_same,twice_congr hr,← he,
        ← twice_congr ha,twice_split,hm]
  · refine (core_replacement G _ ?_ ?_).trans hc
    · rw [hc]
      intro x hx
      have heq : nbr (replaceInside G F S) S x = nbr F S x := by
        apply filter_congr
        exact fun y hy => hr x hx y hy
      rw [heq]
      exact hf x hx
    · rw [hc]
      intro x hx y
      exact (replace_outside x y (fun h => hx h.1)).mp

private theorem replace_inverse (hg : G ∈ coreGraphs H S m) (F : SimpleGraph (Fin n)) :
    replaceInside (replaceInside G F S) H S = G := by
  have ha := (mem_filter.mp hg).2.2.2
  apply SimpleGraph.ext
  funext x y
  apply propext
  by_cases h : x ∈ S ∧ y ∈ S
  · exact (replace_inside x y h).trans (ha x h.1 y h.2).symm
  · exact (replace_outside x y h).trans (replace_outside x y h)

/-- Every eligible choice of internal edges has the same multiplicity
under the fixed-edge graph law. -/
theorem uniform_core (H F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (m : ℕ)
    (hh : Thick H S) (hf : Thick F S) (he : twice H S = twice F S) :
    (coreGraphs H S m).card = (coreGraphs F S m).card := by
  apply card_bij' (fun G _ => replaceInside G F S) (fun G _ => replaceInside G H S)
  · exact fun _ hg => replace_family hg hf he
  · exact fun _ hg => replace_family hg hh he.symm
  · exact fun _ hg => replace_inverse hg F
  · exact fun _ hg => replace_inverse hg H

end

end CliqueSubdivisions
