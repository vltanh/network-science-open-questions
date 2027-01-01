module

public import CliqueSubdivisions.PivotActive
public import CliqueSubdivisions.SimplicityEdges

/-! In a simple realization, active stubs give distinct neighbours in
a thick set. A pivotal deletion must meet a marked chain. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {m n D : ℕ} {A : Finset (Fin n)} {T : EdgeSet n} {v : Word A.card m}
    {W : Finset (Fin A.card)} {π : Shuffle m} {G : Finset (Slot m)}

def sites (A : Finset (Fin n)) (v : Word A.card m) (π : Shuffle m) (G : Finset (Slot m)) :=
  (univ.filter (active v π G)).image (name A ∘ v)

lemma sites_mem {i : Slot m} (hi : active v π G i) : name A (v i) ∈ sites A v π G :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

lemma retained_neighbors (hs : Simple (v ∘ π.symm)) {F : SimpleGraph (Fin n)}
    (ha : ∀ i, active v π G i → F.Adj (name A (v i)) (name A (v (mate π i))))
    (x : Fin A.card) :
    (retained v π G x).card ≤ (nbr F (sites A v π G) (name A x)).card := by
  refine card_le_card_of_injOn (fun i => name A (v (mate π i))) ?_ ?_
  · intro i hi
    obtain ⟨he,hh⟩ := mem_filter.mp hi
    rw [← mem_fibre.mp he]
    exact mem_filter.mpr ⟨sites_mem (active_mate hh),ha i hh⟩
  intro i hi j hj he
  have hv := (mem_fibre.mp (mem_filter.mp hi).1).trans (mem_fibre.mp (mem_filter.mp hj).1).symm
  apply π.injective
  apply hs.2
  exact Prod.ext (by simp [oriented,hv]) (name_inj A he)

lemma retained_hubs (hs : Simple (v ∘ π.symm)) {F : SimpleGraph (Fin n)}
    (ha : ∀ i, active v π G i → F.Adj (name A (v i)) (name A (v (mate π i))))
    (hg : Stable v (kernel v π) W G) (hW : ∀ x ∈ W, 3 ≤ freq v x ∧ D ≤ freq v x) :
    W.card ≤ supply F D := by
  have ht : Thick F (sites A v π G) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (active_many hg (mem_filter.mp hi).2).trans (retained_neighbors hs ha _)
  refine card_le_card_of_injOn (name A) ?_ (name_inj A).injOn
  intro x hx
  have hc := retained_high hg hx
  have hp : 0 < (retained v π G x).card := by
    rw [hc]
    exact (show 0 < 3 by decide).trans_le (hW _ hx).1
  obtain ⟨i,hi⟩ := card_pos.mp hp
  have hm : name A x ∈ sites A v π G := by
    rw [← mem_fibre.mp (mem_filter.mp hi).1]
    exact sites_mem (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨subset_core ht hm,(hW _ hx).2.trans
    (hc.ge.trans ((retained_neighbors hs ha _).trans
      (card_le_card (nbr_mono le_rfl (subset_core ht) _))))⟩

lemma same_slot {i j : Slot m} (h : (π i).1 = (π j).1) : j = i ∨ j = mate π i := by
  by_cases he : (π i).2 = (π j).2
  · exact Or.inl (π.injective (Prod.ext h he)).symm
  right
  apply π.injective
  rw [mate,Equiv.apply_symm_apply]
  refine Prod.ext h.symm ?_
  change (π j).2 = !(π i).2
  cases h₁ : (π i).2 <;> cases h₂ : (π j).2 <;> simp [h₁,h₂] at he ⊢

/-- Bound pivotal edges by slots reaching marked terminals in the kernel. -/
lemma pivotal_count (h : Realizes A T (v ∘ π.symm)) (hv : ∀ x, 2 ≤ freq v x)
    (hW : ∀ x ∈ W, 3 ≤ freq v x ∧ D ≤ freq v x) :
    (pivots (hubs D W.card) T).card ≤ (hits v π (marked v (kernel v π) W)).card := by
  have hs := realized_simple h
  obtain ⟨e,he⟩ := h
  let edge (i : Slot m) := (e (π i).1).val
  let U := hits v π (marked v (kernel v π) W)
  suffices pivots (hubs D W.card) T ⊆ U.image edge from
    (card_le_card this).trans card_image_le
  intro f hf
  obtain ⟨hf,_,hn⟩ := mem_filter.mp hf
  by_contra hx
  let i := π.symm (e.symm ⟨f,hf⟩,false)
  have hei : edge i = f := by simp [edge,i]
  have hi : i ∉ U := fun hi => hx (mem_image.mpr ⟨i,hi,hei⟩)
  have hj : mate π i ∉ U := by
    intro hj
    exact hx (mem_image.mpr ⟨_,hj,by simp only [edge,mate,Equiv.apply_symm_apply];exact hei⟩)
  obtain ⟨G,hg,hg'⟩ := active_avoid π hv (fun _ hx => (hW _ hx).1) hi hj
  apply hn
  refine retained_hubs hs ?_ hg hW
  intro j hj
  have hne : edge j ≠ f := by
    intro h'
    have he' := e.injective (Subtype.ext (hei.trans h'.symm))
    rcases same_slot he' with he''|he''
    · rw [he''] at hj
      exact hg' hj
    rw [he''] at hj
    exact hg' (by simpa only [mate_mate] using active_mate hj)
  refine ⟨?_,edge j,mem_erase.mpr ⟨hne,(e _).property⟩,?_⟩
  · apply (name_inj A).ne
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,mate] using hs.1 (π j)
  simpa only [bundle,edge,ends,mate,Function.comp_apply,Equiv.symm_apply_apply] using he (π j)

end

end CliqueSubdivisions.Pivot
