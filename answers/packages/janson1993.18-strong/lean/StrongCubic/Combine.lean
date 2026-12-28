module

public import StrongCubic.Restrict

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace StrongCubic


variable {U V : Vertices}

/-- Complete the injection by matching remaining heads to unused tails. -/
def combine (h : U ⊆ V) (g : Pairing U) (e : Extras h g) : Pairing V where
  toFun i := if hi : i.val.1 ∈ U then liftTails h g (localSlot i hi)
             else (e (restSlot i hi)).val
  inj' i j he := by
    dsimp only at he
    split at he <;> split at he
    · exact Subtype.ext (congrArg (fun x : ↥(heads U) => x.val)
        ((liftTails h g).injective he))
    · next _ hj => exact False.elim ((e (restSlot j hj)).property ⟨_,he⟩)
    · next hi _ => exact False.elim ((e (restSlot i hi)).property ⟨_,he.symm⟩)
    · exact Subtype.ext (congrArg (fun x : ↥(heads (V \ U)) => x.val)
        (e.injective (Subtype.ext he)))

lemma combine_apply (h : U ⊆ V) (g : Pairing U) (e : Extras h g)
    (i : ↥(heads V)) :
    combine h g e i = if hi : i.val.1 ∈ U then liftTails h g (localSlot i hi)
      else (e (restSlot i hi)).val := rfl

lemma combine_agrees (h : U ⊆ V) (g : Pairing U) (e : Extras h g) :
    Agrees h (combine h g e) g := by
  intro i
  have hi : (inc h true i).val.1 ∈ U := (mem_slots.mp i.property).1
  rw [combine_apply,dite_eq_left hi]
  rfl

lemma combine_right (h : U ⊆ V) (g : Pairing U) (e : Extras h g)
    (j : ↥(heads (V \ U))) :
    combine h g e (inc sdiff_subset true j) = (e j).val := by
  have hj : (inc sdiff_subset true j).val.1 ∉ U :=
    (mem_sdiff.mp (mem_slots.mp j.property).1).2
  rw [combine_apply,dite_eq_right hj]
  rfl

lemma eq_combine (h : U ⊆ V) {g : Pairing U} {e : Extras h g} {f : Pairing V}
    (ha : Agrees h f g)
    (hb : ∀ j : ↥(heads (V \ U)), f (inc sdiff_subset true j) = (e j).val) :
    f = combine h g e := by
  apply Embedding.ext
  intro i
  by_cases hi : i.val.1 ∈ U
  · exact (ha (localSlot i hi)).trans ((combine_agrees h g e (localSlot i hi)).symm)
  · exact (hb (restSlot i hi)).trans ((combine_right h g e (restSlot i hi)).symm)

def apart (h : U ⊆ V) (g : Pairing U) (q : Pairing (V \ U)) : Extras h g where
  toFun j := ⟨inc sdiff_subset false (q j), by
    rintro ⟨i,hi⟩
    exact inc_ne h false (g i) (q j) hi⟩
  inj' _ _ he := q.injective ((inc sdiff_subset false).injective (congrArg Subtype.val he))

lemma apart_agrees (h : U ⊆ V) (g : Pairing U) (q : Pairing (V \ U)) :
    Agrees sdiff_subset (combine h g (apart h g q)) q :=
  fun j => combine_right h g _ j

lemma extra_count (h : U ⊆ V) (g : Pairing U) :
    (Fintype.card (Extras h g) : ℤ) =
    extCount (splits V) (merges V) (splits U) (merges U) := by
  unfold Extras extCount
  rw [Fintype.card_embedding_eq, Fintype.card_compl_set, Fintype.card_range]
  simp only [Fintype.card_coe,heads_compl h,head_count,tail_count]

end StrongCubic
