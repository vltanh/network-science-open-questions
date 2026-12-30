module

public import SparseColours.FixedCorePeel

/-! Representing induced subgraphs and witnesses by positions in a simple word. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

variable {V : Type} [Fintype V] {q k m u t : ℕ}

def positions (ω : Fresh V m) (S : Finset V) :=
  univ.filter fun i => (ω.val i).val.1 ∈ S ∧ (ω.val i).val.2 ∈ S

private lemma map_all (ω : Fresh V m) :
    (univ : Finset (Fin m)).val.map ω.val = edgeBag ω := by
  have he : (↑(List.ofFn (id : Fin m → Fin m)) : Multiset (Fin m)) = univ.val := by
    rw [Multiset.Nodup.ext (Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr
      Function.injective_id)) (Finset.nodup _)]
    intro i
    simp
  rw [← he,Multiset.map_coe,List.map_ofFn]
  rfl

lemma map_positions (ω : Fresh V m) (S : Finset V) :
    (positions ω S).val.map ω.val = insideSet S (edgeBag ω) := by
  rw [positions,filter_val,insideSet,← map_all,Multiset.filter_map]
  rfl

lemma count_positions (ω : Fresh V m) (S : Finset V) :
    (positions ω S).card = (insideSet S (edgeBag ω)).card := by
  rw [← map_positions,Multiset.card_map]
  rfl

lemma bound_positions (ω : Fresh V m) (S : Finset V) :
    (positions ω S).card ≤ S.card^2 := by
  let f := fun i => ({(ω.val i).val.1,(ω.val i).val.2} : Finset V)
  have h : Set.MapsTo f (positions ω S) (S.powersetCard 2) := by
    intro i hi
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hi
    refine mem_powersetCard.mpr ⟨?_,card_pair (Occ.ends (ω.val i))⟩
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact hl
    · exact (mem_singleton.mp h).symm ▸ hr
  have hb := card_le_card_of_injOn f h (Function.Injective.injOn ω.property)
  rw [card_powersetCard] at hb
  exact hb.trans (Nat.choose_le_pow _ _)

lemma part_le (ω : Fresh V m) (I : Finset (Fin m)) :
    I.val.map ω.val ≤ edgeBag ω := by
  rw [← map_all]
  exact Multiset.map_le_map (val_le_iff.mpr (subset_univ I))

lemma part_word (ω : Fresh V m) {I : Finset (Fin m)} (ht : I.card = t) :
    ∃ w : Fresh V t, edgeBag w = I.val.map ω.val := by
  let e : Fin t ≃ I := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans ht)).symm
  let f : Fin t → Fin m := fun i => e i
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hp : (↑(List.ofFn f) : Multiset (Fin m)) = I.val := by
    rw [Multiset.Nodup.ext (Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hf)) (Finset.nodup _)]
    intro i
    rw [Multiset.mem_coe,List.mem_ofFn,mem_val]
    constructor
    · rintro ⟨j,rfl⟩
      exact (e j).property
    · intro hi
      exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
  refine ⟨⟨ω.val ∘ f,ω.property.comp hf⟩,?_⟩
  rw [← hp,Multiset.map_coe,List.map_ofFn]
  rfl

lemma core_word (ω : Fresh V m) (ht : (insideSet (core q (edgeBag ω)) (edgeBag ω)).card = t) :
    ∃ w : Fresh V t, edgeBag w = insideSet (core q (edgeBag ω)) (edgeBag ω) := by
  obtain ⟨w,hw⟩ := part_word ω ((count_positions ω _).trans ht)
  exact ⟨w,hw.trans (map_positions ω _)⟩

variable [NeZero q]

lemma witness_positions {ω : Fresh V m} {I : Finset (Fin m)}
    (hw : witness q u k (I.val.map ω.val)) :
    I ⊆ positions ω (core q (edgeBag ω)) := by
  have h := witness_core (part_le ω I) hw
  intro i hi
  have he := ends_mem_vertices (Multiset.mem_map_of_mem ω.val (mem_val.mpr hi))
  exact mem_filter.mpr ⟨mem_univ _,h he.1,h he.2⟩

end SparseColours.Fixed
