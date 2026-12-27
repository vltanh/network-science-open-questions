module

public import BranchOrder.Local

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace BranchOrder


variable {X : Type} [TopologicalSpace X]

/-- A component contains each preconnected set it meets. -/
theorem component_trace {R : Set X} (con : IsPreconnected R) (p : X) :
    IsPreconnected ((Subtype.val : connectedComponent p → X) ⁻¹' R) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_inter_range, Subtype.range_coe]
  rcases (R ∩ connectedComponent p).eq_empty_or_nonempty with e | ⟨x, hx, xp⟩
  · rw [e]
    exact isPreconnected_empty
  · have sub : R ⊆ connectedComponent p := by
      rw [connectedComponent_eq xp]
      exact con.subset_connectedComponent hx
    rwa [inter_eq_self_of_subset_left sub]

/-- Each component is locally connected under the finite frontier condition. See `thm:component`. -/
theorem component_rims {X : Type} [TopologicalSpace X] [T3Space X]
    (h : ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ n, Few (frontier U) n) (p : X) :
    LocallyConnectedSpace (connectedComponent p) := by
  have : ConnectedSpace (connectedComponent p) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x O hO
  rw [IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at hO
  obtain ⟨P, hp, sub⟩ := hO
  obtain ⟨K, m, cl, e⟩ := exists_mem_nhds_isClosed_subset hp
  obtain ⟨U, hu, s, n, bd⟩ := h x.val K m
  obtain ⟨R, con, cov⟩ := (components _ _).mp bd
  let f : connectedComponent p → X := Subtype.val
  have cf : Continuous f := continuous_subtypeVal
  let V := f ⁻¹' closure U
  let S (i : Fin n) := f ⁻¹' R i
  have v : V ∈ 𝓝 x := cf.continuousAt.preimage_mem_nhds (Filter.mem_of_superset hu subset_closure)
  have union : ⋃ i, S i = f ⁻¹' frontier U := by rw [cov, preimage_iUnion]
  have incl : frontier V ⊆ ⋃ i, S i := by
    rw [union]
    exact (cf.frontier_preimage_subset _).trans (preimage_mono frontier_closure_subset)
  have span : ⋃ i, S i ⊆ closure V := by
    rw [union]
    exact (preimage_mono frontier_subset_closure).trans subset_closure
  obtain ⟨A, a, c, d⟩ := piece v S (fun i => component_trace (con i) p) incl span
  have closed : IsClosed V := isClosed_closure.preimage cf
  rw [closed.closure_eq] at d
  exact ⟨A, a, c, d.trans ((preimage_mono ((closure_minimal s cl).trans e)).trans sub)⟩

variable [T2Space X] [CompactSpace X]

theorem clopen_cut (p : X) {x : X} (out : x ∉ connectedComponent p) :
    ∃ C : Set X, IsClopen C ∧ p ∈ C ∧ x ∉ C := by
  rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at out
  obtain ⟨C, hc⟩ := not_forall.mp out
  exact ⟨C.val, C.2.1, C.2.2, hc⟩

/-- Clopen cuts remove each foreign component from a finite frontier.
The chosen open neighborhood has its closure in the prescribed set. -/
theorem thin (h : ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ n, Few (frontier U) n)
    (p : X) {O : Set X} (ho : O ∈ 𝓝 p) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ closure V ⊆ O ∧ frontier V ⊆ connectedComponent p := by
  obtain ⟨K, m, cl, e⟩ := exists_mem_nhds_isClosed_subset ho
  obtain ⟨U, hu, s, n, bd⟩ := h p K m
  obtain ⟨R, con, cov⟩ := (components _ _).mp bd
  have cut (i : Fin n) : ∃ C : Set X, IsClopen C ∧ p ∈ C ∧ R i ∩ C ⊆ connectedComponent p := by
    by_cases incl : R i ⊆ connectedComponent p
    · exact ⟨univ, isClopen_univ, mem_univ _, inter_subset_left.trans incl⟩
    obtain ⟨x, hx, out⟩ := not_subset.mp incl
    obtain ⟨C, cc, cp, cx⟩ := clopen_cut p out
    refine ⟨C, cc, cp, ?_⟩
    rintro y ⟨hy, yc⟩
    have yx := (con i).subset_connectedComponent hy hx
    exact (cx (cc.connectedComponent_subset yc yx)).elim
  choose C cp base keep using cut
  have cc := isClopen_iInter_of_finite cp
  refine ⟨interior U ∩ ⋂ i, C i, isOpen_interior.inter cc.isOpen,
    ⟨mem_interior_iff_mem_nhds.mpr hu, mem_iInter.mpr base⟩,
    (closure_minimal (inter_subset_left.trans (interior_subset.trans s)) cl).trans e, ?_⟩
  intro x hx
  have side := frontier_inter_subset _ _ hx
  rw [cc.frontier_eq, inter_empty, union_empty, cc.isClosed.closure_eq] at side
  have xU := frontier_interior_subset side.1
  rw [cov] at xU
  obtain ⟨i, hi⟩ := mem_iUnion.mp xU
  exact keep i ⟨hi, mem_iInter.mp side.2 i⟩

end BranchOrder
