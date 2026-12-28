module

public import StrongCubic.Marked

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace StrongCubic


variable {U V : Vertices} {c : Bool}

lemma labels_union (V : Vertices) : species false V ∪ species true V = V := by
  ext v
  cases h : v.2 <;> simp [h]

lemma card_labels (V : Vertices) : V.card = splits V + merges V := by
  have d : Disjoint (species false V) (species true V) := by
    rw [disjoint_left]
    intro v h g
    exact Bool.false_ne_true ((mem_species.mp h).2.symm.trans (mem_species.mp g).2)
  exact (congrArg card (labels_union V).symm).trans (card_union_of_disjoint d)

lemma count_sdiff (h : U ⊆ V) (c : Bool) :
    (species c (V \ U)).card = (species c V).card - (species c U).card := by
  have e : species c (V \ U) = species c V \ species c U := by
    ext v
    by_cases g : v.2 = c <;> simp [g]
  rw [e]
  exact card_sdiff_of_subset (filter_subset_filter _ h)

lemma slot_count (c : Bool) (V : Vertices) :
    (slots c V).card = V.card + (species c V).card := by
  unfold slots
  rw [card_union_of_disjoint]
  · rw [card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).1),
      card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).1)]
  · rw [disjoint_left]
    rintro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    simp

lemma head_count (V : Vertices) : (heads V).card = splits V + 2*merges V := by
  rw [slot_count,card_labels]
  unfold merges
  omega

lemma tail_count (V : Vertices) : (tails V).card = 2*splits V + merges V := by
  rw [slot_count,card_labels]
  unfold splits
  omega

lemma heads_compl (h : U ⊆ V) :
    (heads (V \ U)).card = (heads V).card - (heads U).card := by
  simp only [heads,slot_count,count_sdiff h,card_sdiff_of_subset h]
  have ha := card_le_card h
  have hb : (species true U).card ≤ (species true V).card :=
    card_le_card (filter_subset_filter _ h)
  omega

lemma slots_mono (h : U ⊆ V) (c : Bool) : slots c U ⊆ slots c V := by
  intro i hi
  exact mem_slots.mpr ⟨h (mem_slots.mp hi).1,(mem_slots.mp hi).2⟩

def inc (h : U ⊆ V) (c : Bool) : ↥(slots c U) ↪ ↥(slots c V) where
  toFun i := ⟨i.val,slots_mono h c i.property⟩
  inj' _ _ he := Subtype.ext (congrArg (fun x : ↥(slots c V) => x.val) he)

def localSlot (i : ↥(slots c V)) (h : i.val.1 ∈ U) : ↥(slots c U) :=
  ⟨i.val,mem_slots.mpr ⟨h,(mem_slots.mp i.property).2⟩⟩

def restSlot (i : ↥(slots c V)) (h : i.val.1 ∉ U) : ↥(slots c (V \ U)) :=
  localSlot i (mem_sdiff.mpr ⟨(mem_slots.mp i.property).1,h⟩)

lemma inc_ne (h : U ⊆ V) (c : Bool) (i : ↥(slots c U)) (j : ↥(slots c (V \ U))) :
    inc h c i ≠ inc sdiff_subset c j := by
  intro he
  have h' : i.val = j.val := congrArg Subtype.val he
  exact (mem_sdiff.mp (mem_slots.mp j.property).1).2
    (h' ▸ (mem_slots.mp i.property).1)

end StrongCubic
