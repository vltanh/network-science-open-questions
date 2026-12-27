module

public import BranchOrder.Spokes

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


variable {ι : Type} {F : ι → Type} [∀ i, TopologicalSpace (F i)]
  (o : ∀ i, F i) [Nonempty ι]

/-- A connected piece of the punctured bouquet meeting a spoke lies in that spoke. -/
theorem single_spoke [∀ i, T2Space (F i)] {C : Set (Bouquet o)}
    (hc : IsPreconnected C) (out : vertex o ∉ C) (i : ι)
    {x : F i} (hx : spoke o i x ∈ C) : C ⊆ range (spoke o i) := by
  let U := coord o i ⁻¹' {o i}ᶜ
  have sub : U ⊆ range (spoke o i) := fun _ h => ⟨_, off_center o h⟩
  have cov : C ⊆ U ∪ (range (spoke o i))ᶜ := by
    intro y hy
    by_cases h : y ∈ range (spoke o i)
    · obtain ⟨a, rfl⟩ := h
      left
      change coord o i (spoke o i a) ≠ o i
      rw [coord_spoke]
      rintro rfl
      exact out (spoke_base o i ▸ hy)
    · exact Or.inr h
  have dis : C ∩ (U ∩ (range (spoke o i))ᶜ) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr (fun _ h => h.2.2 (sub h.2.1))
  rcases isPreconnected_iff_subset_of_disjoint.mp hc _ _
      (isOpen_compl_singleton.preimage (continuous_coord o i))
      (closed_spoke o i).isClosed_range.isOpen_compl cov dis with h | h
  · exact h.trans sub
  · exact (h hx (mem_range_self x)).elim

variable [Fintype ι]

/-- Excluding a marked point in each spoke forces every smaller neighborhood
to have a separate frontier component there. -/
theorem center_lower [∀ i, T2Space (F i)] [∀ i, ConnectedSpace (F i)]
    [∀ i, Nontrivial (F i)] {m : ℕ} (h : AtMost (vertex o) m) : Fintype.card ι ≤ m := by
  choose q hq using (fun i => exists_ne (o i))
  let O := ⋂ i, coord o i ⁻¹' {q i}ᶜ
  have op : IsOpen O := isOpen_iInter_of_finite (fun i =>
    isOpen_compl_singleton.preimage (continuous_coord o i))
  have base : vertex o ∈ O := mem_iInter.mpr (fun i => (hq i).symm)
  obtain ⟨V, hv, sub, few⟩ := h O (op.mem_nhds base)
  have out : vertex o ∉ frontier V := fun hv' => hv'.2 (mem_interior_iff_mem_nhds.mpr hv)
  obtain ⟨C, con, cov⟩ := (components _ _).mp few
  have meets (i : ι) : ∃ x : F i, ∃ j, spoke o i x ∈ C j := by
    have has : o i ∈ spoke o i ⁻¹' V := by
      change spoke o i (o i) ∈ V
      rw [spoke_base]
      exact mem_of_mem_nhds hv
    have miss : q i ∉ spoke o i ⁻¹' V := by
      intro hn
      exact (mem_iInter.mp (sub hn) i) (coord_spoke o i (q i))
    obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr
      ⟨⟨o i, has⟩, fun e => miss (e.symm ▸ mem_univ _)⟩
    have mem : spoke o i x ∈ frontier V := (continuous_spoke o i).frontier_preimage_subset V hx
    rw [cov] at mem
    exact ⟨x, mem_iUnion.mp mem⟩
  choose x f hf using meets
  have no (j : Fin m) : vertex o ∉ C j := by
    rw [cov] at out
    exact fun e => out (mem_iUnion.mpr ⟨_, e⟩)
  have inj : Injective f := by
    intro i j eq
    by_contra ne
    have mem : spoke o j (x j) ∈ C (f i) := eq.symm ▸ hf j
    obtain ⟨y, ey⟩ := single_spoke o (con _) (no _) i (hf i) mem
    have e : x j = o j :=
      (coord_spoke o j _).symm.trans ((congrArg (coord o j) ey).symm.trans (coord_other o (Ne.symm ne) y))
    rw [e, spoke_base] at mem
    exact no _ mem
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-- Joining open pieces at the center joins their frontiers by disjoint union. -/
theorem center_upper (rim : ∀ i, SmallRims (F i)) :
    OpenWitness (vertex o) (Fintype.card ι) := by
  intro O hO
  have localBasis (i : ι) := rim i (o i) (spoke o i ⁻¹' O)
    ((continuous_spoke o i).continuousAt.preimage_mem_nhds (by rw [spoke_base]; exact hO))
  choose U sub op base conn bd using localBasis
  let V := ⋂ i, coord o i ⁻¹' U i
  have vo : IsOpen V := isOpen_iInter_of_finite (fun i => (op i).preimage (continuous_coord o i))
  have vb : vertex o ∈ V := mem_iInter.mpr base
  have part (i : ι) : spoke o i ⁻¹' V = U i := by
    ext x
    constructor
    · intro h
      have hx : coord o i (spoke o i x) ∈ U i := mem_iInter.mp h i
      rwa [coord_spoke] at hx
    · intro hx
      apply mem_iInter.mpr
      intro j
      change coord o j (spoke o i x) ∈ U j
      by_cases e : j = i
      · subst j
        rwa [coord_spoke]
      · rw [coord_other o e]
        exact base j
  refine ⟨V, ?_, vo, vb, ⟨⟨_, vb⟩, isPreconnected_of_forall (vertex o) ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, eq⟩ := on_spoke o x
    exact eq ▸ (show spoke o i (coord o i x) ∈ O from sub i (mem_iInter.mp hx i))
  · intro x hx
    obtain ⟨i, eq⟩ := on_spoke o x
    refine ⟨spoke o i '' U i, ?_, ⟨_, base i, spoke_base o i⟩,
      ⟨_, mem_iInter.mp hx i, eq⟩, (conn i).2.image _ (continuous_spoke o i).continuousOn⟩
    rw [image_subset_iff, part]
  · let C (i : ι) := spoke o i '' frontier (U i)
    have cov : frontier V = ⋃ i, C i := by
      ext x
      constructor
      · intro hx
        rw [vo.frontier_eq] at hx
        obtain ⟨i, miss⟩ := not_forall.mp (mt mem_iInter.mpr hx.2)
        change coord o i x ∉ U i at miss
        have ne : coord o i x ≠ o i := fun e => miss (e.symm ▸ base i)
        refine mem_iUnion.mpr ⟨i, coord o i x, ?_, off_center o ne⟩
        rw [(op i).frontier_eq]
        exact ⟨(continuous_coord o i).closure_preimage_subset _
          (closure_mono (iInter_subset _ i) hx.1), miss⟩
      · intro hx
        obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
        apply (continuous_spoke o i).frontier_preimage_subset V
        rwa [part]
    let e := (Fintype.equivFin ι).symm
    exact (components _ _).mpr ⟨fun j => C (e j),
      fun j => (bd _).2.image _ (continuous_spoke o (e j)).continuousOn,
      cov.trans (e.surjective.iUnion_comp C).symm⟩

end BranchOrder
