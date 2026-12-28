module

public import StrongCubic.Defs

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace StrongCubic


@[simp] lemma mem_species {v : Vertex} {c : Bool} {V : Vertices} :
    v ∈ species c V ↔ v ∈ V ∧ v.2 = c := mem_filter

@[simp] lemma mem_slots {x : Slot} {c : Bool} {V : Vertices} :
    x ∈ slots c V ↔ x.1 ∈ V ∧ (x.2 = false ∨ x.1.2 = c) := by
  obtain ⟨v, b⟩ := x
  cases b <;> simp [slots]

lemma closed_full {V : Vertices} (f : Pairing V) : Closed f V :=
  fun i _ => (mem_slots.mp (f i).property).1

lemma closed_inter {V U W : Vertices} {f : Pairing V}
    (h : Closed f U) (g : Closed f W) : Closed f (U ∩ W) := by
  intro i hi
  obtain ⟨a,b⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨h i a, g i b⟩

@[simp] lemma mem_atoms {C : Vertices → Prop} {U A : Vertices} :
    A ∈ atoms C U ↔ A ⊆ U ∧ Source C A := by simp [atoms]

lemma source_unique {V A B : Vertices} {f : Pairing V}
    (ha : Source (Closed f) A) (hb : Source (Closed f) B)
    {v : Vertex} (h : v ∈ A) (g : v ∈ B) : A = B := by
  have hi : (A ∩ B).Nonempty := ⟨v,mem_inter.mpr ⟨h,g⟩⟩
  have hc := closed_inter ha.2.1 hb.2.1
  exact Subset.antisymm
    (Subset.trans (ha.2.2 _ inter_subset_left hi hc) inter_subset_right)
    (Subset.trans (hb.2.2 _ inter_subset_right hi hc) inter_subset_left)

lemma sources_disjoint {V U : Vertices} (f : Pairing V) :
    (atoms (Closed f) U : Set Vertices).PairwiseDisjoint id := by
  intro A ha B hb ne
  exact disjoint_left.mpr fun _ h g =>
    ne (source_unique (mem_atoms.mp ha).2 (mem_atoms.mp hb).2 h g)

lemma atoms_nonempty {V : Vertices} (f : Pairing V) (h : V.Nonempty) :
    (atoms (Closed f) V).Nonempty := by
  let F := V.powerset.filter (fun U => U.Nonempty ∧ Closed f U)
  have he : V ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h,closed_full f⟩
  obtain ⟨A,ha,minA⟩ := exists_min_image F card ⟨V,he⟩
  obtain ⟨g,nh,hc⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp g
  refine ⟨A,mem_atoms.mpr ⟨sub,nh,hc,?_⟩⟩
  intro W hw hn hwc
  have hl := minA W (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans hw sub),hn,hwc⟩)
  exact (eq_of_subset_of_card_le hw hl).symm.subset

lemma atoms_subset {C : Vertices → Prop} {U V : Vertices} (h : U ⊆ V) :
    atoms C U ⊆ atoms C V := by
  intro A ha
  exact mem_atoms.mpr ⟨Subset.trans (mem_atoms.mp ha).1 h, (mem_atoms.mp ha).2⟩

lemma atoms_union {V U : Vertices} {f : Pairing V}
    {F : Finset Vertices} (h : F ⊆ atoms (Closed f) U) :
    atoms (Closed f) (F.biUnion id) = F := by
  ext A
  constructor
  · intro ha
    obtain ⟨sub,src⟩ := mem_atoms.mp ha
    obtain ⟨v,hv⟩ := src.1
    obtain ⟨B,hb,hx⟩ := mem_biUnion.mp (sub hv)
    exact (source_unique src (mem_atoms.mp (h hb)).2 hv hx).symm ▸ hb
  · intro ha
    exact mem_atoms.mpr ⟨fun _ hv => mem_biUnion.mpr ⟨A,ha,hv⟩, (mem_atoms.mp (h ha)).2⟩

lemma charge_zero {V U : Vertices} {f : Pairing V} (h : ¬Closed f U) :
    charge (Closed f) U = 0 := by
  apply ite_eq_right
  intro he
  apply h
  intro i hi
  obtain ⟨A,ha,hx⟩ := mem_biUnion.mp (he.symm ▸ hi : i.val.1 ∈ (atoms (Closed f) U).biUnion id)
  exact (mem_atoms.mp ha).1 ((mem_atoms.mp ha).2.2.1 i hx)

/-- Summing over all unions of source components gives zero. See `lem:cancel`. -/
theorem cancellation {V : Vertices} (f : Pairing V) (h : V.Nonempty) :
    ∑ U ∈ V.powerset, charge (Closed f) U = 0 := by
  unfold charge
  rw [← sum_filter, ← sum_powerset_neg_one_pow_card_of_nonempty (atoms_nonempty f h)]
  refine sum_bij (fun U _ => atoms (Closed f) U) ?_ ?_ ?_ (by intros; rfl)
  · exact fun _ hu => mem_powerset.mpr (atoms_subset (mem_powerset.mp (mem_filter.mp hu).1))
  · intro A ha B hb he
    exact (mem_filter.mp ha).2.symm.trans ((congrArg (fun F => Finset.biUnion F id) he).trans
      (mem_filter.mp hb).2)
  · intro F hf
    have sub := mem_powerset.mp hf
    have hs := atoms_union sub
    refine ⟨F.biUnion id,mem_filter.mpr ⟨mem_powerset.mpr ?_, by rw [hs]⟩,hs⟩
    intro v hv
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hv
    exact (mem_atoms.mp (sub ha)).1 hx

end StrongCubic
