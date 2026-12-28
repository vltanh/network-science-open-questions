module

public import StrongCubic.Slots

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace StrongCubic


variable {U V : Vertices} {h : U ⊆ V} {f : Pairing V} {g : Pairing U}

/-- The large pairing agrees with all arcs ending in the smaller pairing. -/
def Agrees (h : U ⊆ V) (f : Pairing V) (g : Pairing U) :=
  ∀ i, f (inc h true i) = inc h false (g i)

def restrict (h : U ⊆ V) (f : Pairing V) (hc : Closed f U) : Pairing U where
  toFun i := localSlot (f (inc h true i))
    (hc _ (mem_slots.mp i.property).1)
  inj' _ _ he := (inc h true).injective (f.injective
    (congrArg (inc h false) he))

lemma restrict_agrees (h : U ⊆ V) (hc : Closed f U) :
    Agrees h f (restrict h f hc) := fun _ => rfl

lemma Agrees.restrict_eq (ha : Agrees h f g) (hc : Closed f U) :
    restrict h f hc = g := by
  apply Embedding.ext
  intro i
  exact (inc h false).injective (ha i)

lemma Agrees.closed_iff (ha : Agrees h f g) {W : Vertices} (hw : W ⊆ U) :
    Closed f W ↔ Closed g W := by
  constructor
  · intro hc i hi
    have hx := hc (inc h true i) hi
    rw [ha i] at hx
    exact hx
  · intro hc i hi
    have hx := ha (localSlot i (hw hi))
    change f i = _ at hx
    rw [hx]
    exact hc _ hi

lemma Agrees.closed (ha : Agrees h f g) : Closed f U :=
  (ha.closed_iff (Subset.refl U)).mpr (closed_full g)

lemma Agrees.source_iff (ha : Agrees h f g) {W : Vertices} (hw : W ⊆ U) :
    Source (Closed f) W ↔ Source (Closed g) W := by
  refine and_congr_right fun _ => and_congr (ha.closed_iff hw) ?_
  exact forall_congr' fun X => forall_congr' fun hx => forall_congr' fun _ =>
    imp_congr_left (ha.closed_iff (Subset.trans hx hw))

lemma Agrees.charge_eq (ha : Agrees h f g) :
    charge (Closed f) U = charge (Closed g) U := by
  have he : atoms (Closed f) U = atoms (Closed g) U := by
    ext W
    rw [mem_atoms,mem_atoms]
    exact and_congr_right fun hw => ha.source_iff hw
  unfold charge
  rw [he]

def liftTails (h : U ⊆ V) (g : Pairing U) : ↥(heads U) ↪ ↥(tails V) :=
  g.trans (inc h false)

abbrev Extras (h : U ⊆ V) (g : Pairing U) :=
  ↥(heads (V \ U)) ↪ ↥(Set.range (liftTails h g))ᶜ

def extra (h : U ⊆ V) (f : Pairing V) (g : Pairing U) (ha : Agrees h f g) :
    Extras h g where
  toFun j := ⟨f (inc sdiff_subset true j), by
    rintro ⟨i,hi⟩
    exact inc_ne h true i j (f.injective ((ha i).trans hi))⟩
  inj' i j he := (inc sdiff_subset true).injective (f.injective (congrArg Subtype.val he))

end StrongCubic
