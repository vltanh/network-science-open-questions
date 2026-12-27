module

public import Arms.Defs

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


/-- Represent the frontier in a subspace by its ambient points. See `lem:relative`. -/
theorem relative {X : Type} [TopologicalSpace X] (A U : Set X) :
    rim A U = Subtype.val '' frontier ((Subtype.val : A → X) ⁻¹' U) := by
  rw [frontier_eq_closure_inter_closure, ← preimage_compl]
  ext x
  change x ∈ A ∩ closure (A ∩ U) ∩ closure (A ∩ Uᶜ) ↔ _
  simp only [mem_image, mem_inter_iff, closure_subtype, Subtype.image_preimage_val]
  constructor
  · rintro ⟨⟨h, u⟩, v⟩
    exact ⟨⟨x, h⟩, ⟨u, v⟩, rfl⟩
  · rintro ⟨⟨x, h⟩, ⟨u, v⟩, rfl⟩
    exact ⟨⟨h, u⟩, v⟩

variable {X : Type} [TopologicalSpace X] {p : X} {o : Prop} {A B U V : Set X}

theorem rim_mono (ab : A ⊆ B) : rim A U ⊆ rim B U :=
  inter_subset_inter (inter_subset_inter ab (closure_mono (inter_subset_inter_left U ab)))
    (closure_mono (sdiff_subset_sdiff_left ab))

theorem rim_sub (A U : Set X) : rim A U ⊆ frontier U := by
  rw [frontier_eq_closure_inter_closure]
  exact inter_subset_inter ((inter_subset_right).trans (closure_mono inter_subset_right))
    (closure_mono (fun _ h => h.2))

theorem rim_restrict (v : IsOpen V) (ab : V ∩ A ⊆ B) :
    V ∩ rim A U ⊆ rim B U := by
  rintro x ⟨xv, ⟨xa, xu⟩, xt⟩
  exact ⟨⟨ab ⟨xv, xa⟩, closure_mono (t := B ∩ U) (s := V ∩ (A ∩ U)) (fun _ h => ⟨ab ⟨h.1, h.2.1⟩, h.2.2⟩)
    (v.inter_closure ⟨xv, xu⟩)⟩, closure_mono (t := B \ U) (s := V ∩ (A \ U)) (fun _ h => ⟨ab ⟨h.1, h.2.1⟩, h.2.2⟩)
    (v.inter_closure ⟨xv, xt⟩)⟩

theorem rim_same (ab : A ⊆ B) (v : IsOpen V) (ba : V ∩ B ⊆ A)
    (f : frontier U ⊆ V) : rim B U = rim A U :=
  Subset.antisymm (fun _ h => rim_restrict v ba ⟨f (rim_sub _ _ h), h⟩) (rim_mono ab)

theorem Simple.larger (h : Simple o p A) (ab : A ⊆ B)
    (w : ∀ O ∈ 𝓝 p, ∃ U, allowed o p U ∧ U ⊆ O ∧ IsPreconnected (rim B U)) :
    Simple o p B := by
  obtain ⟨m, ⟨O, op, lo⟩, _⟩ := h
  exact ⟨ab m, ⟨O, op, fun U a b => (lo U a b).mono (rim_mono ab)⟩, w⟩

end Arms
