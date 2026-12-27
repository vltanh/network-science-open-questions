module

public import BranchOrder.Center

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


/-- Off the vertex, small open neighborhoods can be taken inside a single spoke. -/
theorem outer_upper {ι : Type} [Nonempty ι] {F : ι → Type}
    [∀ i, TopologicalSpace (F i)] [∀ i, T2Space (F i)]
    (o : ∀ i, F i) (rim : ∀ i, SmallRims (F i)) {x : Bouquet o}
    (hx : x ≠ vertex o) : OpenWitness x 1 := by
  obtain ⟨i, ne⟩ := some_coord o hx
  have eq := off_center o ne
  intro O hO
  have ho : spoke o i ⁻¹' O ∩ {o i}ᶜ ∈ 𝓝 (coord o i x) :=
    Filter.inter_mem ((continuous_spoke o i).continuousAt.preimage_mem_nhds (by rw [eq]; exact hO))
      (isOpen_compl_singleton.mem_nhds ne)
  obtain ⟨U, sub, op, base, con, bd⟩ := rim i _ _ ho
  have e : spoke o i '' U = coord o i ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change coord o i (spoke o i z) ∈ U
      rwa [coord_spoke]
    · intro hy
      exact ⟨coord o i y, hy, off_center o (sub hy).2⟩
  have vo : IsOpen (spoke o i '' U) := e.symm ▸ op.preimage (continuous_coord o i)
  refine ⟨spoke o i '' U, image_subset_iff.mpr (fun _ h => (sub h).1), vo,
    ⟨_, base, eq⟩, con.image _ (continuous_spoke o i).continuousOn, ?_⟩
  have frontier_eq : frontier (spoke o i '' U) = spoke o i '' frontier U := by
    rw [vo.frontier_eq, op.frontier_eq, (closed_spoke o i).closure_image_eq,
      image_sdiff (spoke_inverse o i).injective]
  rw [frontier_eq]
  exact one_component (bd.2.image _ (continuous_spoke o i).continuousOn)

/-- The vertex has exact order equal to the size of the index set. Other points have order one. See `thm:bouquet`. -/
theorem bouquet_profile {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → Type}
    [∀ i, TopologicalSpace (F i)] [∀ i, T3Space (F i)] [∀ i, ConnectedSpace (F i)]
    [∀ i, Nontrivial (F i)] (o : ∀ i, F i) (rim : ∀ i, SmallRims (F i)) :
    ConnectedSpace (Bouquet o) ∧ LocallyConnectedSpace (Bouquet o) ∧
      Profile (vertex o) (Fintype.card ι) := by
  have con := connected_bouquet o
  have nt : Nontrivial (Bouquet o) := (spoke_inverse o (Classical.arbitrary ι)).injective.nontrivial
  have up := center_upper o rim
  have low : At (vertex o) (Fintype.card ι) :=
    ⟨open_to_bound up, fun _ h => center_lower o h⟩
  have other (x : Bouquet o) (hx : x ≠ vertex o) : At x 1 ∧ OpenWitness x 1 := by
    have h := outer_upper o rim hx
    exact ⟨⟨open_to_bound h, positive_order x⟩, h⟩
  refine ⟨con, finite_rims ?_, ⟨low, up⟩, other⟩
  intro x O hO
  by_cases e : x = vertex o
  · subst x
    obtain ⟨U, hu, sub, few⟩ := low.1 O hO
    exact ⟨U, hu, sub, _, few⟩
  · obtain ⟨U, hu, sub, few⟩ := (other x e).1.1 O hO
    exact ⟨U, hu, sub, _, few⟩

end BranchOrder
