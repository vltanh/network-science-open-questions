module

public import PortCurve.Embed

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace PortCurve


/-- Singletons or empty intersections along threads imply the uniform neighborhood condition. See `lem:mesh`. -/
theorem shrink_mesh {A X : Type} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]
    [CompactSpace X] (D : Diagram A) (H : ℕ → A → Set X) (cl : ∀ n a, IsClosed (H n a))
    (fixed : ∀ n x y, y ∈ D.cell n x → H n y = H n x)
    (sub : ∀ n a, H (n+1) a ⊆ H n a) (single : ∀ a, (⋂ n, H n a).Subsingleton) :
    ∀ p, ∀ U ∈ 𝓝 p, ∃ m, ∀ n ≥ m, ∀ a, p ∈ H n a → H n a ⊆ U := by
  intro p U u
  by_contra! bad
  let B := fun n => {v : X × A | p ∈ H n v.2 ∧ v.1 ∈ H n v.2 ∧ v.1 ∉ interior U}
  have nested : ∀ n, B (n+1) ⊆ B n := fun n v h =>
    ⟨sub n _ h.1, sub n _ h.2.1, h.2.2⟩
  have closed : ∀ n, IsClosed (B n) := by
    intro n
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨x,a⟩ h
    let T := {z | p ∈ H n a ∧ z ∈ H n a ∧ z ∉ interior U}
    have tc : IsClosed T := by
      by_cases t : p ∈ H n a
      · have eq : T = H n a ∩ (interior U)ᶜ := by ext; simp [T,t]
        rw [eq]
        exact (cl _ _).inter isOpen_interior.isClosed_compl
      · have eq : T = ∅ := by ext; simp [T,t]
        rw [eq]
        exact isClosed_empty
    refine ⟨Tᶜ ×ˢ D.cell n a, ?_, tc.isOpen_compl.prod (D.clopen _ _).isOpen, h, D.center n a⟩
    rintro ⟨z,d⟩ ⟨zt,da⟩ k
    have m : p ∈ H n d ∧ z ∈ H n d ∧ z ∉ interior U := k
    rw [fixed n a d da] at m
    exact zt m
  have hit : ∀ m, (B m).Nonempty := by
    intro m
    obtain ⟨n, le, a, hp, neg⟩ := bad m
    obtain ⟨x, hx, hu⟩ := Set.not_subset.mp neg
    exact ⟨(x,a), (show Antitone B from antitone_nat_of_succ_le nested) le
      ⟨hp, hx, fun z => hu (interior_subset z)⟩⟩
  obtain ⟨⟨x,a⟩, all⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B
    nested hit (closed 0).isCompact closed
  have m := mem_iInter.mp all
  have e : x = p := single a (mem_iInter.mpr fun n => (m n).2.1) (mem_iInter.mpr fun n => (m n).1)
  exact (m 0).2.2 (e.symm ▸ mem_interior_iff_mem_nhds.mpr u)

/-- The common set condition passes to any embedded subspace. See `lem:inherited`. -/
theorem inherited {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (e : IsEmbedding f) {b : ℕ} (h : Admits Y b) : Admits X b := by
  obtain ⟨P, r⟩ := h
  refine ⟨f ⁻¹' P, fun p O m => ?_⟩
  rw [e.toIsInducing.nhds_eq_comap, Filter.mem_comap] at m
  obtain ⟨V, v, sub⟩ := m
  obtain ⟨W, w, i, t, low, two⟩ := r (f p) V v
  have fm := e.continuous.frontier_preimage_subset W
  have le : (frontier (f ⁻¹' W)).encard ≤ (frontier W).encard :=
    encard_le_encard_of_injOn (f := f) (fun _ h => fm h) e.injective.injOn
  exact ⟨f ⁻¹' W, e.continuous.continuousAt.preimage_mem_nhds w,
    (preimage_mono i).trans sub, fun _ a => t (fm a), le.trans low, fun a => le.trans (two a)⟩

end PortCurve
