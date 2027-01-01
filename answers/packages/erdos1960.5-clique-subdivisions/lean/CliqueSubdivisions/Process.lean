module

public import CliqueSubdivisions.Defs

/-! Correspondence between possible edge sets and labelled simple graphs. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

/-- The set of potential edge indices present in a labelled graph. -/
def listed (G : SimpleGraph (Fin n)) : EdgeSet n :=
  univ.filter fun e => ∃ x y, G.Adj x y ∧ (edgeLabels n e).val = {x,y}

theorem listed_host (S : EdgeSet n) : listed (host S) = S := by
  ext e
  rw [listed,mem_filter]
  constructor
  · rintro ⟨_,x,y,⟨_,i,hi,hpair⟩,he⟩
    have h : i = e := (edgeLabels n).injective (Subtype.ext (hpair.trans he.symm))
    exact h ▸ hi
  · intro he
    obtain ⟨x,y,hne,hxy⟩ := card_eq_two.mp (mem_powersetCard.mp (edgeLabels n e).property).2
    exact ⟨mem_univ _,x,y,⟨hne,e,he,hxy⟩,hxy⟩

theorem host_listed (G : SimpleGraph (Fin n)) : host (listed G) = G := by
  ext x y
  constructor
  · rintro ⟨hne,e,he,hxy⟩
    obtain ⟨u,v,huv,h⟩ := (mem_filter.mp he).2
    have hp : ({x,y} : Finset (Fin n)) = {u,v} := hxy.symm.trans h
    have hx : x ∈ ({u,v} : Finset (Fin n)) := hp ▸ mem_insert_self x {y}
    have hy : y ∈ ({u,v} : Finset (Fin n)) := by rw [← hp]; simp
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      first | exact huv | exact huv.symm | contradiction
  · intro hxy
    let p : ↥((univ : Finset (Fin n)).powersetCard 2) :=
      ⟨{x,y},mem_powersetCard.mpr ⟨subset_univ _,card_pair hxy.ne⟩⟩
    let e := (edgeLabels n).symm p
    have h : (edgeLabels n e).val = {x,y} :=
      congrArg Subtype.val ((edgeLabels n).apply_symm_apply p)
    exact ⟨hxy.ne,e,mem_filter.mpr ⟨mem_univ _,x,y,hxy,h⟩,h⟩

theorem host_bijective (n : ℕ) : Function.Bijective (host (n := n)) :=
  Function.bijective_iff_has_inverse.mpr ⟨listed,listed_host,host_listed⟩

end

end CliqueSubdivisions
