module

public import StrongCubic.Sources

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace StrongCubic


variable {V U : Vertices} {f : Pairing V}

lemma delete_source (h : U ∈ atoms (Closed f) V) :
    atoms (Closed f) (V \ U) = (atoms (Closed f) V).erase U := by
  ext A
  constructor
  · intro ha
    refine mem_erase.mpr ⟨?_, atoms_subset sdiff_subset ha⟩
    rintro rfl
    obtain ⟨v,hv⟩ := (mem_atoms.mp h).2.1
    exact (mem_sdiff.mp ((mem_atoms.mp ha).1 hv)).2 hv
  · intro ha
    obtain ⟨ne,ht⟩ := mem_erase.mp ha
    obtain ⟨s,t⟩ := mem_atoms.mp ht
    exact mem_atoms.mpr ⟨fun _ hv => mem_sdiff.mpr
      ⟨s hv,fun g => ne (source_unique t (mem_atoms.mp h).2 hv g)⟩,t⟩

lemma covers_iff {C : Vertices → Prop} :
    (atoms C V).biUnion id = V ↔ ∀ v ∈ V, ∃ A ∈ atoms C V, v ∈ A := by
  constructor
  · intro he v hv
    exact mem_biUnion.mp (he.symm ▸ hv : v ∈ (atoms C V).biUnion id)
  · intro h
    ext v
    rw [mem_biUnion]
    exact ⟨fun ⟨A,ha,hv⟩ => (mem_atoms.mp ha).1 hv,h v⟩

lemma cover_compl (h : U ∈ atoms (Closed f) V) :
    (atoms (Closed f) (V \ U)).biUnion id = V \ U ↔
    (atoms (Closed f) V).biUnion id = V := by
  rw [covers_iff,covers_iff,delete_source h]
  constructor
  · intro hc v hv
    by_cases g : v ∈ U
    · exact ⟨U,h,g⟩
    obtain ⟨A,ha,hx⟩ := hc v (mem_sdiff.mpr ⟨hv,g⟩)
    exact ⟨A,(mem_erase.mp ha).2,hx⟩
  · intro hc v hv
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hv
    obtain ⟨A,ha,g⟩ := hc v hx
    exact ⟨A,mem_erase.mpr ⟨by rintro rfl; contradiction,ha⟩,g⟩

lemma charge_compl (h : U ∈ atoms (Closed f) V) :
    charge (Closed f) (V \ U) = -charge (Closed f) V := by
  unfold charge
  by_cases g : (atoms (Closed f) V).biUnion id = V
  · rw [ite_eq_left ((cover_compl h).mpr g), ite_eq_left g,delete_source h,
      ← card_erase_add_one h,pow_succ]
    ring
  · rw [ite_eq_right (mt (cover_compl h).mp g), ite_eq_right g, neg_zero]

/-- The component of a marked vertex contributes one negative sign. See `lem:marked`. -/
theorem marked {V : Vertices} (f : Pairing V) :
    -(V.card : ℤ) * charge (Closed f) V =
    ∑ U ∈ V.powerset,
      if Source (Closed f) U then (U.card : ℤ) * charge (Closed f) (V \ U) else 0 := by
  rw [← sum_filter]
  change _ = ∑ U ∈ atoms (Closed f) V, (U.card : ℤ) * charge (Closed f) (V \ U)
  simp_rw [sum_congr rfl (fun U (hu : U ∈ atoms (Closed f) V) =>
    congrArg (fun z : ℤ => (U.card : ℤ) * z) (charge_compl hu))]
  rw [← sum_mul]
  by_cases h : (atoms (Closed f) V).biUnion id = V
  · have e : (V.card : ℤ) = ∑ U ∈ atoms (Closed f) V, (U.card : ℤ) := by
      have he := card_biUnion (sources_disjoint (U := V) f)
      rw [h] at he
      exact_mod_cast he
    rw [e]
    ring
  · have he : charge (Closed f) V = 0 := ite_eq_right h
    simp [he]

end StrongCubic
