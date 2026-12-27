module

public import BranchOrder.Transfer

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


theorem small_factor {X : Type} [TopologicalSpace X] [T1Space X] [Nontrivial X]
    [ConnectedSpace X] [LocallyConnectedSpace X] (x : X) {O : Set X} (h : O ∈ 𝓝 x) :
    ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsConnected U ∧ (frontier U).Nonempty := by
  obtain ⟨q, e⟩ := exists_ne x
  obtain ⟨U, sub, op, hx, con⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstance : LocallyConnectedSpace X) x _
    (Filter.inter_mem h (isOpen_compl_singleton.mem_nhds e.symm))
  have ne : U ≠ univ := fun z => (sub (z.symm ▸ mem_univ q)).2 rfl
  exact ⟨U, sub.trans inter_subset_left, op, hx, con, nonempty_frontier_iff.mpr ⟨⟨x, hx⟩, ne⟩⟩

theorem cross {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U : Set X} {V : Set Y}
    (hu : IsConnected U) (hv : IsConnected V) (u : (frontier U).Nonempty)
    (v : (frontier V).Nonempty) : IsConnected (frontier (U ×ˢ V)) := by
  obtain ⟨a, ha⟩ := u
  obtain ⟨b, hb⟩ := v
  have ua := frontier_subset_closure ha
  have vb := frontier_subset_closure hb
  rw [frontier_prod_eq]
  refine ⟨⟨(a,b), Or.inl ⟨ua, hb⟩⟩, isPreconnected_of_forall (a,b) ?_⟩
  rintro ⟨x,y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
  · refine ⟨closure U ×ˢ ({y} : Set Y) ∪ ({a} : Set X) ×ˢ closure V,
      union_subset_union (prod_mono Subset.rfl (singleton_subset_iff.mpr hy))
        (prod_mono (singleton_subset_iff.mpr ha) Subset.rfl),
      Or.inr ⟨rfl, vb⟩, Or.inl ⟨hx, rfl⟩, ?_⟩
    exact (hu.closure.2.prod isPreconnected_singleton).union (a,y) ⟨ua, rfl⟩
      ⟨rfl, frontier_subset_closure hy⟩ (isPreconnected_singleton.prod hv.closure.2)
  · refine ⟨closure U ×ˢ ({b} : Set Y) ∪ ({x} : Set X) ×ˢ closure V,
      union_subset_union (prod_mono Subset.rfl (singleton_subset_iff.mpr hb))
        (prod_mono (singleton_subset_iff.mpr hx) Subset.rfl),
      Or.inl ⟨ua, rfl⟩, Or.inr ⟨rfl, hy⟩, ?_⟩
    exact (hu.closure.2.prod isPreconnected_singleton).union (x,b)
      ⟨frontier_subset_closure hx, rfl⟩ ⟨rfl, vb⟩ (isPreconnected_singleton.prod hv.closure.2)

/-- Connected frontiers from transverse slices of a product. See `thm:product`. -/
theorem product_rims (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] [Nontrivial X] [Nontrivial Y]
    [ConnectedSpace X] [ConnectedSpace Y] [LocallyConnectedSpace X] [LocallyConnectedSpace Y] :
    SmallRims (X × Y) := by
  rintro ⟨x,y⟩ O h
  obtain ⟨A, a, B, b, sub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨U, ua, ou, xu, cu, u⟩ := small_factor x a
  obtain ⟨V, vb, ov, yv, cv, v⟩ := small_factor y b
  exact ⟨U ×ˢ V, (prod_mono ua vb).trans sub, ou.prod ov, ⟨xu, yv⟩, cu.prod cv, cross cu cv u v⟩

end BranchOrder
