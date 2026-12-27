module

public import Arms.Arcs

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


/-- A closed connected subset joins any chosen pair in an open component. See `lem:bridge`. -/
theorem bridge {X : Type} [TopologicalSpace X] [RegularSpace X] [LocallyConnectedSpace X]
    {U : Set X} (u : IsOpen U) {x y : X} (hy : y ∈ connectedComponentIn U x) :
    ∃ K ⊆ U, IsClosed K ∧ IsConnected K ∧ x ∈ K ∧ y ∈ K := by
  let R (a b : X) := ∃ K ⊆ U, IsClosed K ∧ IsConnected K ∧ a ∈ K ∧ b ∈ K
  have small : ∀ z ∈ U, ∃ K ∈ 𝓝 z, K ⊆ U ∧ IsClosed K ∧ IsConnected K := by
    intro z m
    obtain ⟨V, v, cl, s⟩ := exists_mem_nhds_isClosed_subset (u.mem_nhds m)
    let W := connectedComponentIn (interior V) z
    have wz : z ∈ W := mem_connectedComponentIn (mem_interior_iff_mem_nhds.mpr v)
    refine ⟨closure W, Filter.mem_of_superset
      (isOpen_interior.connectedComponentIn.mem_nhds wz) subset_closure,
      ?_, isClosed_closure, IsConnected.closure ⟨⟨z, wz⟩, isPreconnected_connectedComponentIn⟩⟩
    exact (cl.closure_subset_iff.mpr
      ((connectedComponentIn_subset _ _).trans interior_subset)).trans s
  have join : ∀ a b, R x a → R a b → R x b := by
    rintro a b ⟨K, sk, ck, k, xk, ak⟩ ⟨L, sl, cl, l, al, bl⟩
    exact ⟨K ∪ L, union_subset sk sl, ck.union cl, k.union ⟨a, ak, al⟩ l, Or.inl xk, Or.inr bl⟩
  let H := {z | R x z}
  have left : IsOpen H := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have zu : z ∈ U := by obtain ⟨K, s, _, _, _, m⟩ := hz; exact s m
    obtain ⟨K, n, s, cl, c⟩ := small z zu
    exact Filter.mem_of_superset n fun b hb =>
      join z b hz ⟨K, s, cl, c, mem_of_mem_nhds n, hb⟩
  have right : IsOpen (U \ H) := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    obtain ⟨K, n, s, cl, c⟩ := small z hz.1
    exact Filter.mem_of_superset n fun b hb =>
      ⟨s hb, fun e => hz.2 (join b z e ⟨K, s, cl, c, hb, mem_of_mem_nhds n⟩)⟩
  have ux := connectedComponentIn_nonempty_iff.mp (show (connectedComponentIn U x).Nonempty
    from ⟨y, hy⟩)
  obtain ⟨K, n, s, cl, c⟩ := small x ux
  have hx : x ∈ H := ⟨K, s, cl, c, mem_of_mem_nhds n, mem_of_mem_nhds n⟩
  have cov : connectedComponentIn U x ⊆ H ∪ (U \ H) :=
    fun z hz => or_iff_not_imp_left.mpr fun e => ⟨connectedComponentIn_subset _ _ hz, e⟩
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union left right
    (disjoint_left.mpr fun _ a b => b.2 a) cov ⟨x, mem_connectedComponentIn ux, hx⟩ hy

end Arms
